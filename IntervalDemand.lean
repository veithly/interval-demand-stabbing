/- Copyright (c) 2026 Interval Demand Stabbing contributors. MIT license. -/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.Sort

namespace IntervalDemand

open Finset

variable {α : Type*} [LinearOrder α]

structure Job (α : Type*) where
  left : α
  right : α
  demand : ℕ

def hits (S : Finset α) (j : Job α) : Finset α :=
  S.filter (fun x => j.left ≤ x ∧ x ≤ j.right)

def meets (S : Finset α) (j : Job α) : Prop :=
  j.demand ≤ (hits S j).card

def feasible (S : Finset α) (jobs : List (Job α)) : Prop :=
  ∀ j ∈ jobs, meets S j

def byDeadline (jobs : List (Job α)) : Prop :=
  jobs.Pairwise (fun a b => a.right ≤ b.right)

def takeLargest (S : Finset α) : ℕ → Finset α
  | 0 => ∅
  | k + 1 => if h : S.Nonempty then insert (S.max' h) (takeLargest (S.erase (S.max' h)) k) else ∅

theorem hits_mono (j : Job α) {U V : Finset α} (h : U ⊆ V) : hits U j ⊆ hits V j :=
  fun _ hx => Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

theorem meets_mono (j : Job α) {U V : Finset α} (h : U ⊆ V) (hU : meets U j) :
    meets V j := hU.trans (card_le_card (hits_mono j h))

theorem hits_subset (S : Finset α) (j : Job α) : hits S j ⊆ S := filter_subset _ _

theorem hits_union (U V : Finset α) (j : Job α) : hits (U ∪ V) j = hits U j ∪ hits V j :=
  Finset.filter_union _ _ _

theorem hits_sdiff (U V : Finset α) (j : Job α) : hits (U \ V) j = hits U j \ hits V j := by
  ext x
  simp only [hits, mem_filter, mem_sdiff]
  tauto

theorem largest_spec (S : Finset α) (k : ℕ) :
    takeLargest S k ⊆ S ∧ (takeLargest S k).card = min k S.card ∧
      (∀ x ∈ takeLargest S k, ∀ y ∈ S, y ∉ takeLargest S k → y ≤ x) := by
  induction k generalizing S with
  | zero => simp [takeLargest]
  | succ k ih =>
    rw [takeLargest]
    split
    · rename_i hs
      let p := S.max' hs
      have hp : p ∈ S := max'_mem _ _
      obtain ⟨hsub, hcard, hlarge⟩ := ih (S.erase p)
      change insert p (takeLargest (S.erase p) k) ⊆ S ∧
        (insert p (takeLargest (S.erase p) k)).card = min (k + 1) S.card ∧
        (∀ x ∈ insert p (takeLargest (S.erase p) k), ∀ y ∈ S,
          y ∉ insert p (takeLargest (S.erase p) k) → y ≤ x)
      have hnot : p ∉ takeLargest (S.erase p) k := fun h =>
        (Finset.mem_erase.mp (hsub h)).1 rfl
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with he | he
        · exact he ▸ hp
        · exact (mem_erase.mp (hsub he)).2
      · rw [card_insert_of_notMem hnot, hcard]
        have hsize := card_erase_add_one hp
        omega
      · intro x hx y hy hn
        rcases mem_insert.mp hx with he | he
        · rw [he]
          exact S.le_max' y hy
        · have hyn : y ≠ p := fun h => hn (mem_insert.mpr (Or.inl h))
          have hy' : y ∈ S.erase p := mem_erase.mpr ⟨hyn, hy⟩
          exact hlarge x he y hy' (fun h => hn (mem_insert.mpr (Or.inr h)))
    · rename_i hs
      have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [he]

def free (A G : Finset α) (j : Job α) : Finset α := hits (A \ G) j

def addition (A G : Finset α) (j : Job α) : Finset α :=
  takeLargest (free A G j) (j.demand - (hits G j).card)

def extend (A G : Finset α) (j : Job α) : Finset α := G ∪ addition A G j

def greedy (A G : Finset α) : List (Job α) → Finset α
  | [] => G
  | j :: js => greedy A (extend A G j) js

#print axioms largest_spec

end IntervalDemand

namespace IntervalDemand

open Finset

variable {α : Type*} [LinearOrder α]

theorem addition_subset_free (A G : Finset α) (j : Job α) :
    addition A G j ⊆ free A G j := (largest_spec _ _).1

theorem addition_rightmost (A G : Finset α) (j : Job α) {x y : α}
    (hx : x ∈ addition A G j) (hy : y ∈ free A G j) (hy' : y ∉ addition A G j) :
    y ≤ x := (largest_spec _ _).2.2 _ hx _ hy hy'

theorem free_mem {A G : Finset α} {j : Job α} {x : α} :
    x ∈ free A G j ↔ x ∈ A ∧ x ∉ G ∧ j.left ≤ x ∧ x ≤ j.right := by
  simp only [free, hits, mem_filter, mem_sdiff]
  tauto

theorem extend_keeps (A G : Finset α) (j : Job α) : G ⊆ extend A G j :=
  subset_union_left

theorem extend_subset {A G : Finset α} (j : Job α) (hGA : G ⊆ A) :
    extend A G j ⊆ A := by
  apply union_subset hGA
  intro x hx
  exact (free_mem.mp (addition_subset_free A G j hx)).1

theorem extend_meets {A G : Finset α} (j : Job α) (hGA : G ⊆ A) (hA : meets A j) :
    meets (extend A G j) j := by
  let X := addition A G j
  have hX : X ⊆ free A G j := addition_subset_free A G j
  have hXhit : hits X j = X := by
    apply le_antisymm (hits_subset X j)
    intro x hx
    obtain ⟨_, _, h₁, h₂⟩ := free_mem.mp (hX hx)
    exact mem_filter.mpr ⟨hx, h₁, h₂⟩
  have hGA' := hits_mono j hGA
  have hCardGA := card_le_card hGA'
  have hfree : (free A G j).card = (hits A j).card - (hits G j).card := by
    rw [free, hits_sdiff, card_sdiff_of_subset hGA']
  have hAvail : j.demand - (hits G j).card ≤ (free A G j).card := by
    unfold meets at hA
    omega
  have hXcard : X.card = j.demand - (hits G j).card :=
    (largest_spec (free A G j) _).2.1.trans (min_eq_left hAvail)
  have hD : Disjoint (hits G j) X := Finset.disjoint_left.mpr
    (fun x hxG hxX => (free_mem.mp (hX hxX)).2.1 (hits_subset G j hxG))
  unfold meets extend
  change j.demand ≤ (hits (G ∪ X) j).card
  rw [hits_union, hXhit, card_union_of_disjoint hD, hXcard]
  omega

theorem replace_hits_le (O Y D : Finset α) (j : Job α)
    (hYO : Y ⊆ O) (hOD : Disjoint O D) (hSize : Y.card ≤ D.card)
    (hReplace : (hits Y j).Nonempty → D ⊆ hits D j) :
    (hits O j).card ≤ (hits ((O \ Y) ∪ D) j).card := by
  have hY := hits_mono j hYO
  have hYc := card_le_card hY
  have hDis : Disjoint (hits O j \ hits Y j) (hits D j) := Finset.disjoint_left.mpr
    (fun x h₁ h₂ => Finset.disjoint_left.mp hOD
      (hits_subset O j (mem_sdiff.mp h₁).1) (hits_subset D j h₂))
  have hSize' : (hits Y j).card ≤ (hits D j).card := by
    by_cases h : (hits Y j).Nonempty
    · exact (card_le_card (hits_subset Y j)).trans (hSize.trans (card_le_card (hReplace h)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  rw [hits_union, hits_sdiff, card_union_of_disjoint hDis, card_sdiff_of_subset hY]
  omega

theorem exchange (A G O : Finset α) (j : Job α) (js : List (Job α))
    (hGO : G ⊆ O) (hOA : O ⊆ A) (hOj : meets O j)
    (hFuture : feasible O js) (hRight : ∀ k ∈ js, j.right ≤ k.right) :
    ∃ P : Finset α, extend A G j ⊆ P ∧ P ⊆ A ∧ P.card = O.card ∧ feasible P js := by
  let X := addition A G j
  let D := X \ O
  let B := X ∩ O
  let U := hits G j
  let R := hits O j
  let Room := R \ (U ∪ B)
  have hX : X ⊆ free A G j := addition_subset_free A G j
  have hXR : B ⊆ R := by
    intro x hx
    obtain ⟨hx', hxO⟩ := mem_inter.mp hx
    obtain ⟨_, _, lo, hi⟩ := free_mem.mp (hX hx')
    exact mem_filter.mpr ⟨hxO, lo, hi⟩
  have hUR : U ⊆ R := hits_mono j hGO
  have hUV : U ∪ B ⊆ R := union_subset hUR hXR
  have hUB : Disjoint U B := Finset.disjoint_left.mpr
    (fun x hxU hxB => (free_mem.mp (hX (mem_inter.mp hxB).1)).2.1
      (hits_subset G j hxU))
  have hBoundX : X.card ≤ j.demand - U.card :=
    (Nat.le_of_eq (largest_spec (free A G j) _).2.1).trans (min_le_left _ _)
  have hDemand : j.demand ≤ R.card := hOj
  have hOldSize : U.card ≤ R.card := card_le_card hUR
  have hDX : D.card + B.card = X.card := card_sdiff_add_card_inter X O
  have hRoom : Room.card = R.card - (U.card + B.card) := by
    unfold Room
    rw [card_sdiff_of_subset hUV, card_union_of_disjoint hUB]
  have hEnough : D.card ≤ Room.card := by omega
  obtain ⟨Y, hY, hYcard⟩ := Finset.exists_subset_card_eq hEnough
  have hYR (z : α) (hz : z ∈ Y) : z ∈ R := (mem_sdiff.mp (hY hz)).1
  have hYO : Y ⊆ O := fun z hz => hits_subset O j (hYR z hz)
  have hYNotG (z : α) (hz : z ∈ Y) (hG : z ∈ G) : False := by
    have hzU : z ∈ U := mem_filter.mpr ⟨hG, (mem_filter.mp (hYR z hz)).2⟩
    exact (mem_sdiff.mp (hY hz)).2 (mem_union.mpr (Or.inl hzU))
  have hYNotX (z : α) (hz : z ∈ Y) (hx : z ∈ X) : False := by
    have hzB : z ∈ B := mem_inter.mpr ⟨hx, hYO hz⟩
    exact (mem_sdiff.mp (hY hz)).2 (mem_union.mpr (Or.inr hzB))
  have hOD : Disjoint O D := Finset.disjoint_left.mpr
    (fun _ hxO hxD => (mem_sdiff.mp hxD).2 hxO)
  let P := (O \ Y) ∪ D
  have hGP : extend A G j ⊆ P := by
    apply union_subset
    · intro x hx
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hGO hx, fun hy => hYNotG x hy hx⟩))
    · intro x hx
      by_cases ho : x ∈ O
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ho, fun hy => hYNotX x hy hx⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx, ho⟩))
  have hPA : P ⊆ A := by
    apply union_subset
    · exact (sdiff_subset : O \ Y ⊆ O).trans hOA
    · exact fun _ hd => (free_mem.mp (hX (mem_sdiff.mp hd).1)).1
  have hYPcard : P.card = O.card := by
    have hd : Disjoint (O \ Y) D := hOD.mono_left sdiff_subset
    have hc := card_le_card hYO
    change ((O \ Y) ∪ D).card = O.card
    rw [card_union_of_disjoint hd, card_sdiff_of_subset hYO]
    omega
  refine ⟨P, hGP, hPA, hYPcard, ?_⟩
  intro k hk
  have hRep (hn : (hits Y k).Nonempty) : D ⊆ hits D k := by
    obtain ⟨y, hy⟩ := hn
    have hyY := hits_subset Y k hy
    obtain ⟨_, hyLow, _⟩ := mem_filter.mp hy
    have hyR := hYR y hyY
    have hyFree : y ∈ free A G j :=
      free_mem.mpr ⟨hOA (hYO hyY), hYNotG y hyY, (mem_filter.mp hyR).2⟩
    intro x hx
    have hxX := (mem_sdiff.mp hx).1
    have hyx : y ≤ x := addition_rightmost A G j hxX hyFree (hYNotX y hyY)
    have hxj := (free_mem.mp (hX hxX)).2.2.2
    exact mem_filter.mpr ⟨hx, hyLow.trans hyx, hxj.trans (hRight k hk)⟩
  exact (hFuture k hk).trans (replace_hits_le O Y D k hYO hOD (le_of_eq hYcard) hRep)

#print axioms addition_subset_free
#print axioms addition_rightmost
#print axioms extend_keeps
#print axioms extend_subset
#print axioms extend_meets
#print axioms replace_hits_le
#print axioms exchange

end IntervalDemand

namespace IntervalDemand

open Finset

variable {α : Type*} [LinearOrder α]

theorem greedy_from_feasible (A G O : Finset α) (jobs : List (Job α))
    (hs : byDeadline jobs) (hGO : G ⊆ O) (hOA : O ⊆ A) (hO : feasible O jobs) :
    G ⊆ greedy A G jobs ∧ greedy A G jobs ⊆ A ∧
      feasible (greedy A G jobs) jobs ∧ (greedy A G jobs).card ≤ O.card := by
  induction jobs generalizing G O with
  | nil =>
    exact ⟨Subset.rfl, hGO.trans hOA, by simp [feasible], card_le_card hGO⟩
  | cons j js ih =>
    obtain ⟨hRight, hSorted⟩ := List.pairwise_cons.mp hs
    have hOj : meets O j := hO j List.mem_cons_self
    have hRest : feasible O js := fun k hk => hO k (List.mem_cons_of_mem j hk)
    obtain ⟨P, hGP, hPA, hCard, hP⟩ := exchange A G O j js hGO hOA hOj hRest hRight
    obtain ⟨hKeep, hSub, hF, hSize⟩ := ih _ _ hSorted hGP hPA hP
    have hMeet : meets (extend A G j) j :=
      extend_meets j (hGO.trans hOA) (meets_mono j hOA hOj)
    change G ⊆ greedy A (extend A G j) js ∧ greedy A (extend A G j) js ⊆ A ∧
      feasible (greedy A (extend A G j) js) (j :: js) ∧
        (greedy A (extend A G j) js).card ≤ O.card
    refine ⟨(extend_keeps A G j).trans hKeep, hSub, ?_, hCard ▸ hSize⟩
    intro k hk
    rcases List.mem_cons.mp hk with h | h
    · subst k
      exact meets_mono j hKeep hMeet
    · exact hF k h

def sortJobs (jobs : List (Job α)) : List (Job α) :=
  jobs.mergeSort (fun a b => decide (a.right ≤ b.right))

theorem sortJobs_byDeadline (jobs : List (Job α)) : byDeadline (sortJobs jobs) := by
  unfold byDeadline sortJobs
  have h := List.pairwise_mergeSort (le := fun (a b : Job α) => decide (a.right ≤ b.right))
    (fun a b c hab hbc => by
      simpa using (show a.right ≤ c.right from (of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b => by simpa using (le_total a.right b.right)) jobs
  simpa only [decide_eq_true_eq] using h

theorem feasible_sortJobs (S : Finset α) (jobs : List (Job α)) :
    feasible S (sortJobs jobs) ↔ feasible S jobs := by
  simp [feasible, sortJobs]

def admissible (A : Finset α) (jobs : List (Job α)) : Bool :=
  jobs.all (fun j => decide (j.demand ≤ (hits A j).card))

theorem admissible_true (A : Finset α) (jobs : List (Job α)) :
    admissible A jobs = true ↔ feasible A jobs := by
  simp [admissible, feasible, meets]

def solve (A : Finset α) (jobs : List (Job α)) : Option (Finset α) :=
  if admissible A jobs then some (greedy A ∅ (sortJobs jobs)) else none

theorem solve_none_iff (A : Finset α) (jobs : List (Job α)) :
    solve A jobs = none ↔ ∃ j ∈ jobs, (hits A j).card < j.demand := by
  unfold solve admissible
  by_cases h : jobs.all (fun j => decide (j.demand ≤ (hits A j).card)) = true
  · simpa [h] using (show ¬ ∃ j ∈ jobs, (hits A j).card < j.demand from by
      rintro ⟨j, hj, hbad⟩
      exact (not_lt_of_ge (of_decide_eq_true (List.all_eq_true.mp h j hj))) hbad)
  · have hf : jobs.all (fun j => decide (j.demand ≤ (hits A j).card)) = false :=
      Bool.eq_false_iff.mpr h
    simpa [hf, not_le] using List.all_eq_false.mp hf

theorem solve_some_optimal (A : Finset α) (jobs : List (Job α)) (S : Finset α)
    (h : solve A jobs = some S) :
    S ⊆ A ∧ feasible S jobs ∧
      (∀ O : Finset α, O ⊆ A → feasible O jobs → S.card ≤ O.card) := by
  unfold solve at h
  split at h
  · rename_i hAd
    have hEq : greedy A ∅ (sortJobs jobs) = S := Option.some.inj h
    have hA : feasible A jobs := (admissible_true A jobs).mp hAd
    have hA' : feasible A (sortJobs jobs) := (feasible_sortJobs A jobs).mpr hA
    have hsort := sortJobs_byDeadline jobs
    obtain ⟨_, hSA, hSF, _⟩ := greedy_from_feasible A ∅ A (sortJobs jobs)
      hsort (empty_subset _) Subset.rfl hA'
    refine ⟨hEq ▸ hSA, (feasible_sortJobs S jobs).mp (hEq ▸ hSF), ?_⟩
    intro O hOA hOF
    have hOF' := (feasible_sortJobs O jobs).mpr hOF
    obtain ⟨_, _, _, hSize⟩ := greedy_from_feasible A ∅ O (sortJobs jobs)
      hsort (empty_subset _) hOA hOF'
    exact hEq ▸ hSize
  · contradiction

theorem obstruction_impossible (A : Finset α) (jobs : List (Job α)) (h : solve A jobs = none) :
    ¬ ∃ S : Finset α, S ⊆ A ∧ feasible S jobs := by
  obtain ⟨j, hj, hBad⟩ := (solve_none_iff A jobs).mp h
  intro hex
  obtain ⟨S, hSA, hSF⟩ := hex
  exact (not_lt_of_ge (meets_mono j hSA (hSF j hj))) hBad

#print axioms greedy_from_feasible
#print axioms sortJobs_byDeadline
#print axioms feasible_sortJobs
#print axioms admissible_true
#print axioms solve_none_iff
#print axioms solve_some_optimal
#print axioms obstruction_impossible

end IntervalDemand

open IntervalDemand

namespace IntervalDemandFixtures

def allowed : Finset ℤ := {-3, 0, 2, 5, 8, 11}

def jobs : List (Job ℤ) := [⟨2, 8, 2⟩, ⟨-3, 5, 2⟩, ⟨0, 11, 3⟩]

def answer : Finset ℤ := greedy allowed ∅ (sortJobs jobs)

def alternative : Finset ℤ := {2, 5, 11}

theorem multi_demand_example : solve allowed jobs = some answer := by
  rfl

theorem alternative_allowed : alternative ⊆ allowed := by
  intro x hx
  simp only [alternative, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h <;> subst x <;> decide +kernel

theorem alternative_feasible : feasible alternative jobs := by
  intro j hj
  simp only [jobs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with h | h | h <;> subst j <;> unfold meets <;> decide +kernel

theorem impossible_example : solve allowed [⟨3, 4, 1⟩] = none := by decide +kernel

theorem empty_example : solve (∅ : Finset ℤ) [⟨7, -7, 0⟩] = some ∅ := by decide +kernel

theorem impossible_quota_example : solve allowed [⟨0, 5, 4⟩] = none := by decide +kernel

theorem lower_bound_example (O : Finset ℤ) (_ : O ⊆ allowed) (hJ : feasible O jobs) :
    3 ≤ O.card := by
  have h : meets O ⟨0, 11, 3⟩ := hJ _ (by simp [jobs])
  exact h.trans (Finset.card_le_card (hits_subset _ _))

theorem multi_demand_size : answer.card = 3 := by
  obtain ⟨hA, hF, hOpt⟩ := solve_some_optimal allowed jobs _ multi_demand_example
  have hLower := lower_bound_example answer hA hF
  have hUpper := hOpt alternative alternative_allowed alternative_feasible
  have hC : alternative.card = 3 := by decide +kernel
  omega

#print axioms multi_demand_example
#print axioms alternative_allowed
#print axioms alternative_feasible
#print axioms impossible_example
#print axioms empty_example
#print axioms impossible_quota_example
#print axioms lower_bound_example
#print axioms multi_demand_size

end IntervalDemandFixtures
