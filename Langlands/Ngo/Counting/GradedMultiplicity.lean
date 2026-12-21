import Langlands.Ngo.Counting.FactorList
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Recovering graded multiplicities from an alternating sum -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Ngo.Counting
open Geometry.Perverse Nonstandard

variable {α A : Type*} [AddCommGroup A]

/-- The multiplicity of each class with the sign of its degree. -/
def signedMultiplicity (s : Finset ℤ) (l : ℤ → List α) : α →₀ ℤ :=
  ∑ i ∈ s, (i.negOnePow : ℤ) • ((l i).map fun x => Finsupp.single x (1 : ℤ)).sum

private theorem count_apply [DecidableEq α] (l : List α) (x : α) :
    ((l.map fun y => Finsupp.single y (1 : ℤ)).sum) x = l.count x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
      List.count_cons, beq_iff_eq, Nat.cast_add]
    split <;> simp [add_comm]

variable {s : Finset ℤ} {l t : ℤ → List α} {P : ℤ → Set α}

theorem signedMultiplicity_supported (hl : ∀ i ∈ s, ∀ x ∈ l i, x ∈ P i) :
    signedMultiplicity s l ∈ Finsupp.supported ℤ ℤ (⋃ i ∈ s, P i) := by
  classical
  apply (Finsupp.mem_supported' ℤ _).mpr
  intro x hx
  rw [signedMultiplicity, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hn : x ∉ l i := fun h => hx (Set.mem_iUnion₂.mpr ⟨i, hi, hl i hi x h⟩)
  simp [Finsupp.smul_apply, count_apply, List.count_eq_zero_of_not_mem hn]

theorem signedMultiplicity_apply [DecidableEq α]
    (hl : ∀ i ∈ s, ∀ x ∈ l i, x ∈ P i)
    (hp : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ P j → i = j)
    (i : ℤ) (hi : i ∈ s) (x : α) (hx : x ∈ P i) :
    signedMultiplicity s l x = (i.negOnePow : ℤ) * (l i).count x := by
  rw [signedMultiplicity, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i hi]
  · simp [Finsupp.smul_apply, count_apply]
  intro j hj hji
  have hn : x ∉ l j := fun h => hji (hp j hj i hi x (hl j hj x h) hx)
  simp [Finsupp.smul_apply, count_apply, List.count_eq_zero_of_not_mem hn]

theorem signedMultiplicity_sum (f : α → A) (s : Finset ℤ) (l : ℤ → List α) :
    Finsupp.linearCombination ℤ f (signedMultiplicity s l) =
      ∑ i ∈ s, (i.negOnePow : ℤ) • ((l i).map f).sum := by
  simp only [signedMultiplicity, map_sum, map_zsmul, map_list_sum, List.map_map,
    Function.comp_def, Finsupp.linearCombination_single, one_smul]

/-- A family of independent values separates all the graded lists provided
that no class can occur in two distinct degrees. -/
theorem perm_of_alternating_sum (hl : ∀ i ∈ s, ∀ x ∈ l i, x ∈ P i)
    (ht : ∀ i ∈ s, ∀ x ∈ t i, x ∈ P i)
    (hp : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ P j → i = j)
    (f : α → A) (hf : LinearIndepOn ℤ f (⋃ i ∈ s, P i))
    (he : ∑ i ∈ s, (i.negOnePow : ℤ) • ((l i).map f).sum =
      ∑ i ∈ s, (i.negOnePow : ℤ) • ((t i).map f).sum) : ∀ i ∈ s, (l i).Perm (t i) := by
  classical
  rw [← signedMultiplicity_sum, ← signedMultiplicity_sum] at he
  have h := linearIndepOn_iffₛ.mp hf _ (signedMultiplicity_supported hl) _
    (signedMultiplicity_supported ht) he
  intro i hi
  apply List.perm_iff_count.mpr
  intro x
  by_cases hx : x ∈ P i
  · have e := DFunLike.congr_fun h x
    rw [signedMultiplicity_apply hl hp i hi x hx, signedMultiplicity_apply ht hp i hi x hx] at e
    exact Nat.cast_injective (R := ℤ) (mul_left_cancel₀ i.negOnePow.ne_zero e)
  · rw [List.count_eq_zero_of_not_mem (fun h => hx (hl i hi x h)),
      List.count_eq_zero_of_not_mem (fun h => hx (ht i hi x h))]

variable {C : Type*} [Category* C] [Abelian C]

/-- Classes of simple objects allowed in a given degree. -/
def constituentClasses (P : C → Prop) : Set (Skeleton C) :=
  {x | ∃ S, Simple S ∧ P S ∧ toSkeleton S = x}

/-- Recover the semisimplifications from an additive invariant of the
alternating sum. The predicate on simple constituents separates degrees. -/
theorem common_of_alternating_sum (len : LengthInduction C) (s : Finset ℤ)
    (P : ℤ → C → Prop) (K L : ℤ → C)
    (hK : ∀ i, OnSimpleSubquotients (P i) (K i))
    (hL : ∀ i, OnSimpleSubquotients (P i) (L i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ constituentClasses (P i), x ∈ constituentClasses (P j) → i = j)
    (χ : C → A) (hi : ∀ {M N : C}, (M ≅ N) → χ M = χ N)
    (he : ∀ S : ShortComplex C, S.ShortExact → χ S.X₂ = χ S.X₁ + χ S.X₃)
    (hind : LinearIndepOn ℤ (fun a => χ ((fromSkeleton C).obj a)) (⋃ i ∈ s, constituentClasses (P i)))
    (h : ∑ i ∈ s, (i.negOnePow : ℤ) • χ (K i) = ∑ i ∈ s, (i.negOnePow : ℤ) • χ (L i)) :
    ∀ i ∈ s, CommonSemisimplification (K i) (L i) := by
  choose l hl using fun i => exists_factorList len _ _ (hK i)
  choose t ht using fun i => exists_factorList len _ _ (hL i)
  have hh : ∀ i ∈ s, (l i).Perm (t i) := by
    apply perm_of_alternating_sum (fun i _ => (hl i).2) (fun i _ => (ht i).2) hp _ hind
    simp_rw [← fun i => (hl i).sum_eq χ hi he, ← fun i => (ht i).sum_eq χ hi he]
    exact h
  exact fun i hmem => (hl i).common (ht i) (hh i hmem)

end Langlands.Ngo.Counting
