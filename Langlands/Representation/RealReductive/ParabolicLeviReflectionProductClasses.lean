import Langlands.Representation.RealReductive.DualTorusCorootCount
import Langlands.Representation.RealReductive.ParabolicLeviReflectionProductCoordinates
import Mathlib.Data.Finset.SymmDiff

/-! # Counting reflection products modulo real realization -/

set_option autoImplicit false

noncomputable section

open Function Multiplicative
open scoped Matrix symmDiff TensorProduct

namespace Langlands.RealReductive

variable {I : Type*}

private theorem product_eq_noncommProd_symmDiff {M : Type*} [Monoid M] [DecidableEq I]
    (w : I → M) (hcommute : Pairwise (Commute on w)) (hsq : ∀ i, w i * w i = 1)
    (s t : Finset I) :
    s.noncommProd w (hcommute.set_pairwise ↑s) * t.noncommProd w (hcommute.set_pairwise ↑t) =
      (s ∆ t).noncommProd w (hcommute.set_pairwise ↑(s ∆ t)) := by
  let f (z : Finset I) := z.noncommProd w (hcommute.set_pairwise ↑z)
  have hunion {z₁ z₂ : Finset I} (hd : Disjoint z₁ z₂) : f (z₁ ∪ z₂) = f z₁ * f z₂ :=
    Finset.noncommProd_union_of_disjoint hd w _
  have hs : f s = f (s \ t) * f (s ∩ t) :=
    (congrArg f (Finset.sdiff_union_inter s t)).symm.trans (hunion (Finset.disjoint_sdiff_inter s t))
  have ht : f t = f (t \ s) * f (s ∩ t) := by
    rw [Finset.inter_comm s t, ← hunion (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
  have hcomm : Commute (f (s ∩ t)) (f (t \ s)) := by
    apply Finset.noncommProd_commute
    intro j hj
    apply Commute.symm
    apply Finset.noncommProd_commute
    intro i hi
    exact hcommute (ne_of_mem_of_not_mem (Finset.mem_inter.mp hi).1 (Finset.mem_sdiff.mp hj).2).symm
  have hf (z : Finset I) : f z * f z = 1 := by
    have hc := hcommute.set_pairwise (z : Set I)
    change z.noncommProd w hc * z.noncommProd w hc = 1
    rw [← Finset.noncommProd_mul_distrib w w hc hc hc]
    exact (Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i _ => hsq i)).trans (one_pow _)
  change f s * f t = f (s ∆ t)
  rw [hs, ht, hcomm.mul_mul_mul_comm, hf, mul_one, Finset.symmDiff_def,
    hunion (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset)]

variable {J : Type*} [Fintype J]

/-- Sum of the coroot classes with indices in a finite subset. -/
def torusCorootSubsetClass (S : Matrix J J ℤ) (a : I → J → ℤ) (s : Finset I) :
    torusCorootClassSpan S a :=
  ∑ i ∈ s, ⟨(torusDifferenceLattice S).mkQ (a i), Submodule.subset_span (Set.mem_range_self i)⟩

private theorem torusCorootSubsetClass_val (S : Matrix J J ℤ) (a : I → J → ℤ) (s : Finset I) :
    (torusCorootSubsetClass S a s).val = (torusDifferenceLattice S).mkQ (∑ i ∈ s, a i) := by
  change (torusCorootClassSpan S a).subtype (torusCorootSubsetClass S a s) = _
  simp only [torusCorootSubsetClass, map_sum]
  rfl

private theorem two_smul_torusCorootClass (S : Matrix J J ℤ) (a : I → J → ℤ)
    (ha : ∀ i, S *ᵥ a i = -a i) (i : I) :
    (2 : ℤ) • (torusDifferenceLattice S).mkQ (a i) = 0 := by
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_torusDifferenceLattice_iff]
  exact ⟨a i, by rw [ha i, sub_neg_eq_add, two_smul]⟩

private theorem torusCorootSubsetClass_surjective [Fintype I] (S : Matrix J J ℤ) (a : I → J → ℤ)
    (ha : ∀ i, S *ᵥ a i = -a i) : Function.Surjective (torusCorootSubsetClass S a) := by
  classical
  let D := torusDifferenceLattice S
  intro x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.property
  refine ⟨Finset.univ.filter (fun i => c i % 2 = 1), Subtype.ext ?_⟩
  rw [torusCorootSubsetClass_val, map_sum, Finset.sum_filter, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if c i % 2 = 1 then D.mkQ (a i) else 0) = c i • D.mkQ (a i)
  have hp : (if c i % 2 = 1 then D.mkQ (a i) else 0) = (c i % 2) • D.mkQ (a i) := by
    rcases Int.emod_two_eq_zero_or_one (c i) with h | h <;> simp [h]
  calc
    _ = (c i % 2) • D.mkQ (a i) := hp
    _ = (c i % 2 + c i / 2 * 2) • D.mkQ (a i) := by
      rw [add_smul, mul_smul, two_smul_torusCorootClass S a ha, smul_zero, add_zero]
    _ = _ := by rw [mul_comm (c i / 2), Int.emod_add_mul_ediv]

private theorem torusCorootSubsetClass_eq_iff [DecidableEq I]
    (S : Matrix J J ℤ) (a : I → J → ℤ) (ha : ∀ i, S *ᵥ a i = -a i) (s t : Finset I) :
    torusCorootSubsetClass S a s = torusCorootSubsetClass S a t ↔
      (∑ i ∈ s ∆ t, a i) ∈ torusDifferenceLattice S := by
  let D := torusDifferenceLattice S
  let b (i : I) := D.mkQ (a i)
  have htwo (i : I) : b i + b i = 0 := by
    simpa only [two_smul] using two_smul_torusCorootClass S a ha i
  have hsum (z : Finset I) : ∑ i ∈ z, b i + ∑ i ∈ z, b i = 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [htwo, Finset.sum_const_zero]
  have hmem : (∑ i ∈ s ∆ t, a i) ∈ D ↔ D.mkQ (∑ i ∈ s ∆ t, a i) = 0 :=
    (Submodule.Quotient.mk_eq_zero D).symm
  rw [← Subtype.val_inj, torusCorootSubsetClass_val, torusCorootSubsetClass_val, hmem]
  simp only [map_sum]
  change (∑ i ∈ s, b i) = (∑ i ∈ t, b i) ↔ (∑ i ∈ s ∆ t, b i) = 0
  have hp := product_eq_noncommProd_symmDiff (fun i => ofAdd (b i))
    (fun _ _ _ => Commute.all _ _) htwo s t
  simp only [Finset.noncommProd_eq_prod, ← ofAdd_sum, ← ofAdd_add] at hp
  rw [← ofAdd.injective hp]
  exact ⟨fun h => h ▸ hsum t, fun h => add_right_cancel (h.trans (hsum t).symm)⟩

namespace ParabolicPair

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent

/-- When finite reflection products descend exactly for the zero subset class, the
real equivalence of two products is equality of their subset classes. The quotient
therefore has as many classes as there are simultaneous fixed dual evaluations. -/
theorem reflectionProduct_realizationClasses_card [Fintype I] [DecidableEq I]
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} (w : I → Module.End ℝ h)
    (hcommute : Pairwise (Commute on w)) (hsq : ∀ i, w i * w i = 1)
    (S : Matrix J J ℤ) (a : I → J → ℤ) (ha : ∀ i, S *ᵥ a i = -a i)
    (hdescend : ∀ s : Finset I, P.IsRealizedZeroLeviCartanAction
      (s.noncommProd w (hcommute.set_pairwise ↑s)) ↔ (∑ i ∈ s, a i) ∈ torusDifferenceLattice S) :
    (∀ s t : Finset I, (Setoid.ker (torusCorootSubsetClass S a)).r s t ↔
      P.IsRealizedZeroLeviCartanAction
        (s.noncommProd w (hcommute.set_pairwise ↑s) * t.noncommProd w (hcommute.set_pairwise ↑t))) ∧
      Nat.card (Quotient (Setoid.ker (torusCorootSubsetClass S a))) =
        Nat.card (fixedDualTorusCorootEvaluation S a).range := by
  refine ⟨fun s t => ?_, ?_⟩
  · rw [product_eq_noncommProd_symmDiff w hcommute hsq, hdescend]
    exact torusCorootSubsetClass_eq_iff S a ha s t
  · rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (torusCorootSubsetClass_surjective S a ha)),
      card_fixedDualTorusCorootEvaluation_range S a ha]

end ParabolicPair

end Langlands.RealReductive
