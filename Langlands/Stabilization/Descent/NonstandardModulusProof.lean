import Langlands.Stabilization.Descent.NonstandardModulus
import Langlands.TraceFormula.CyclicInductionUniquePlaceTensorMatching
import Mathlib.NumberTheory.NumberField.ProductFormula
import Langlands.Endoscopy.Weighted.JordanDeterminant

/-! # Product formula for the normalization of the stable orbital integrals -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Langlands.Stabilization.Geometric Endoscopy.Weighted Local
open scoped Local GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Classical

namespace Dilation

section Determinant

variable {k L : Type} [Field k]

private theorem quotient_det {E : Type} [AddCommGroup E] [Module k E]
    (f : E →ₗ[k] E) (p r : Submodule k E) (e : r = p) (c : k)
    (hf : p ≤ p.comap f) (hg : r ≤ r.comap (c • f)) :
    LinearMap.det (r.mapQ r (c • f) hg) =
      c ^ Module.finrank k (E ⧸ p) * LinearMap.det (p.mapQ p f hf) := by
  subst r
  rw [← LinearMap.det_smul]
  congr 1
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective p x
  rw [LinearMap.smul_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, LinearMap.smul_apply]
  rfl

theorem determinant [LieRing L] [LieAlgebra k L] (c : k) (hc : c ≠ 0) (X : L) :
    lieDiscriminant k (c • X) =
      c ^ Module.finrank k (L ⧸ LinearMap.ker (LieAlgebra.ad k L X)) * lieDiscriminant k X := by
  change detModuloKernel (LieAlgebra.ad k L (c • X)) = _
  rw [map_smul]
  unfold detModuloKernel lieDiscriminant
  apply quotient_det
  ext y
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_zero, hc, false_or]

end Determinant

variable {F : Type} [Field F] [NumberField F]

private theorem finite (v : FinitePlace F) (x : AtPlace F (.inr v)) :
    modulus (.inr v) x = ‖(show FiniteCompletion F v from x)‖ :=
  (congrFun (TraceFormula.cyclicInductionPlaceAbs_eq_finiteCompletionResidueAbs v) x).symm

private theorem finite_rat (v : FinitePlace F) (q : ℚ) :
    modulus (.inr v) (q : AtPlace F (.inr v)) =
      NumberField.FinitePlace.equivHeightOneSpectrum.symm v (q : F) := by
  rw [finite, NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply, map_ratCast]
  rfl

private theorem unit (v : FinitePlace F) (q : ℚ) (hu : IsScaleUnit v q) :
    modulus (.inr v) (q : AtPlace F (.inr v)) = 1 := by
  obtain ⟨x, hx⟩ := hu
  rw [finite]
  change ‖(q : FiniteCompletion F v)‖ = 1
  have eq : (x.val : FiniteCompletion F v) = (q : FiniteCompletion F v) := by simpa using hx
  rw [← eq]
  exact Valued.toNormedField.norm_eq_one_iff.mpr
    (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
      x.isUnit)

private theorem infinite (w : InfinitePlace F) (q : ℚ) :
    modulus (.inl w) (q : AtPlace F (.inl w)) = w (q : F) ^ w.mult := by
  change ‖(q : InfiniteCompletion F w)‖ ^ w.mult = _
  rw [← map_ratCast (algebraMap F (InfiniteCompletion F w)),
    NumberField.InfinitePlace.Completion.algebraMap_apply]
  rw [← (WithAbs.equiv w.1).apply_symm_apply (q : F)]
  exact congrArg (fun t : ℝ => t ^ w.mult)
    (NumberField.InfinitePlace.Completion.norm_coe (v := w) _)

theorem product (V : Finset (Place F)) (q : ℚ) (hq : q ≠ 0)
    (hi : ∀ w : InfinitePlace F, (Sum.inl w : Place F) ∈ V)
    (hu : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) :
    (∏ v : V, modulus v.val (q : AtPlace F v.val)) = 1 := by
  have left : V.toLeft = Finset.univ := Finset.eq_univ_of_forall fun w =>
    Finset.mem_toLeft.mpr (hi w)
  let f (v : FinitePlace F) := modulus (.inr v) (q : AtPlace F (.inr v))
  have supp : Function.mulSupport f ⊆ (V.toRight : Set (FinitePlace F)) := by
    intro v hv
    exact Finset.mem_toRight.mpr (by_contra fun h => hv (unit v q (hu v h)))
  rw [show (∏ v : V, modulus v.val (q : AtPlace F v.val)) =
       ∏ v ∈ V, modulus v (q : AtPlace F v) from
         Finset.prod_attach V (fun v => modulus v (q : AtPlace F v))]
  conv_lhs => arg 1; rw [← V.toLeft_disjSum_toRight]
  rw [Finset.prod_disjSum, left, ← finprod_eq_prod_of_mulSupport_subset f supp]
  simp only [infinite, f, finite_rat]
  rw [finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w : NumberField.FinitePlace F => w (q : F))]
  exact NumberField.prod_abs_eq_one (by exact_mod_cast hq)

theorem modulus_pow (v : Place F) (x : AtPlace F v) (d : ℕ) :
    modulus v (x ^ d) = modulus v x ^ d := by
  cases v with
  | inl w =>
    change ‖(show InfiniteCompletion F w from x) ^ d‖ ^ w.mult =
      (‖(show InfiniteCompletion F w from x)‖ ^ w.mult) ^ d
    rw [norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  | inr v => rw [finite, finite]; exact norm_pow (show FiniteCompletion F v from x) d

theorem modulus_mul (v : Place F) (x y : AtPlace F v) :
    modulus v (x * y) = modulus v x * modulus v y := by
  cases v with
  | inl w =>
    let a : InfiniteCompletion F w := x
    let b : InfiniteCompletion F w := y
    change ‖a * b‖ ^ w.mult = ‖a‖ ^ w.mult * ‖b‖ ^ w.mult
    rw [norm_mul, mul_pow]
  | inr v =>
    rw [finite, finite, finite]
    exact norm_mul (show FiniteCompletion F v from x) (show FiniteCompletion F v from y)

theorem nonneg (v : Place F) (x : AtPlace F v) : 0 ≤ modulus v x := by
  cases v with
  | inl w => exact pow_nonneg (norm_nonneg (show InfiniteCompletion F w from x)) _
  | inr v => rw [finite]; exact norm_nonneg _

end Dilation

open Nonstandard.Dilation in
theorem nonstandardModulus : NonstandardModulusStatement := by
  intro F _ _ V q hq hi hu
  have hp := product V q hq hi hu
  have hp' (d : ℕ) : (∏ v : V, modulus v.val ((q : AtPlace F v.val) ^ d)) = 1 := by
    simp only [modulus_pow, Finset.prod_pow, hp, one_pow]
  refine ⟨hp, hp', ?_⟩
  intro P X d hd
  have h (v : V) : orbitFactor (P v) ((q : AtPlace F v.val) • X v) =
      Real.sqrt (modulus v.val ((q : AtPlace F v.val) ^ d)) * orbitFactor (P v) (X v) := by
    unfold orbitFactor
    rw [determinant _ (by exact_mod_cast hq), ← orbitDimension, hd, modulus_mul,
      Real.sqrt_mul (nonneg _ _)]
  simp only [h, Finset.prod_mul_distrib]
  rw [← Real.sqrt_prod _ (fun _ _ => nonneg _ _), hp', Real.sqrt_one, one_mul]

end Langlands.Stabilization.Descent.Nonstandard
