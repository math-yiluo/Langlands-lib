import Langlands.Shimura.PEL.HarrisCentralForm
import Langlands.Shimura.PEL.HarrisFormEven

/-! # Rational Gram factorizations with a global norm determinant -/

noncomputable section

open NumberField Langlands.CentralSimple Langlands.CentralSimple.Landherr Langlands.Global
open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL

variable {A R : Type} [Ring A] [Algebra ℚ A] [CommRing R] [Algebra ℚ R]

private theorem tmul_scalar_mul (r : ℚ) (m : A) :
    (1 : R) ⊗ₜ[ℚ] (algebraMap ℚ A r * m) =
      algebraMap R (R ⊗[ℚ] A) (algebraMap ℚ R r) * ((1 : R) ⊗ₜ[ℚ] m) := by
  change (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A) (algebraMap ℚ A r * m) = _
  rw [_root_.map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ R]
  rfl

private theorem real_gram_of_positive_scalar (σ : AlgebraInvolution ℚ A)
    {m : A} {c : ℝ} (hc : 0 < c) (x : (ℝ ⊗[ℚ] A)ˣ)
    (hx : (1 : ℝ) ⊗ₜ[ℚ] m = algebraMap ℝ (ℝ ⊗[ℚ] A) c * x * σ.baseChange ℝ x) :
    ∃ y : (ℝ ⊗[ℚ] A)ˣ, (1 : ℝ) ⊗ₜ[ℚ] m = y * σ.baseChange ℝ y := by
  let d := Units.mk0 √c (Real.sqrt_pos.mpr hc).ne'
  let v := algebraMap ℝ (ℝ ⊗[ℚ] A) √c
  have hv : v * v = algebraMap ℝ (ℝ ⊗[ℚ] A) c := by
    rw [← _root_.map_mul, Real.mul_self_sqrt hc.le]
  refine ⟨scalarUnits d * x, ?_⟩
  change (1 : ℝ) ⊗ₜ[ℚ] m = (v * (x : ℝ ⊗[ℚ] A)) * σ.baseChange ℝ (v * x)
  rw [hx, AlgebraInvolution.apply_mul]
  change _ = (v * (x : ℝ ⊗[ℚ] A)) * (σ.baseChange ℝ x * σ.baseChange ℝ v)
  have hfix : σ.baseChange ℝ v = v := (σ.baseChange ℝ).apply_algebraMap _
  have hcomm : Commute v ((x : ℝ ⊗[ℚ] A) * σ.baseChange ℝ x) := Algebra.commutes _ _
  rw [hfix, ← hv]
  calc
    _ = v * (v * ((x : ℝ ⊗[ℚ] A) * σ.baseChange ℝ x)) := by simp only [mul_assoc]
    _ = _ := by rw [hcomm.eq]; simp only [mul_assoc]

variable {E K DAlg : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [IsScalarTower ℚ E K] [Ring DAlg]
  [Algebra E DAlg] [Algebra K DAlg] [IsScalarTower E K DAlg]
  [Algebra ℚ DAlg] [IsScalarTower ℚ E DAlg] [IsScalarTower ℚ K DAlg]
  {n : ℕ} (D : CentralSimpleUnitaryData E K DAlg n)

local notation "s" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ

/-- A locally standard Harris form whose reduced norm is a global quadratic
norm is isometric to the reference form. -/
theorem exists_harrisGram_isometry_of_globalNorm (m : LocallyStandardRegularForm s) {z : Kˣ}
    (hnorm : harrisFieldNorm D (m.unit : DAlg) = (z : K) * conjugation E K z) :
    ∃ x : DAlgˣ, (m.unit : DAlg) = x * (s) x := by
  let : FiniteDimensional K DAlg := D.finite
  let : Algebra.IsCentral K DAlg := D.central
  let : IsSimpleRing DAlg := D.simple
  apply Landherr.numberFieldLandherr_of_finiteNorm E K DAlg (harrisFixedFieldInvolution D)
    (harrisFixedFieldInvolution_center D) m.unit m.symmetric (m.infinite_factor D)
  intro v
  let L := FiniteCompletion E v
  refine ⟨(z : K) ⊗ₜ[E] (1 : L), ?_⟩
  have hdiag :
      relNorm E K DAlg L ((1 : L) ⊗ₜ[E] (m.unit : DAlg)) =
        harrisFieldNorm D (m.unit : DAlg) ⊗ₜ[E] (1 : L) :=
    UnitaryPoints.relativeNorm_includeRight E K DAlg L m.unit
  rw [hdiag, hnorm]
  change ((z : K) * conjugation E K z) ⊗ₜ[E] (1 : L) =
    ((z : K) ⊗ₜ[E] (1 : L)) * (conjugation E K z ⊗ₜ[E] (1 : L))
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem fieldNorm_ne_neg_norm (m : LocallyStandardRegularForm s) (z : Kˣ) :
    harrisFieldNorm D (m.unit : DAlg) ≠ -((z : K) * conjugation E K z) := by
  intro hz
  obtain ⟨d, hd⟩ := exists_harrisFieldNorm_fixed_unit D m.unit m.symmetric
  let v := Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace E))
  let ρ := NumberField.InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)
  let : Algebra E ℂ := (Complex.ofRealHom.comp ρ).toAlgebra
  let χ : K →ₐ[E] ℂ := IsAlgClosed.lift
  have hp := m.fieldNorm_positive D d hd ρ
  have h := congrArg χ (hd.symm.trans hz)
  rw [χ.commutes, _root_.map_neg, _root_.map_mul,
    ← conjugation_unique E K _ (cmConjugation_ne_one E K)] at h
  have hχ := embedding_cmConjugation E K χ.toRingHom (z : K)
  change χ (cmConjugation E K z) = star (χ (z : K)) at hχ
  rw [hχ] at h
  change (ρ (d : E) : ℂ) = -(χ (z : K) * star (χ (z : K))) at h
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_neg] at h
  exact (not_lt_of_ge (by
    rw [Complex.ofReal_injective h]
    exact neg_nonpos.mpr (Complex.normSq_nonneg _))) hp

/-- A symmetric rational unit with local real and finite adelic similitude
factors and global norm determinant is a rational Gram up to a rational
sign. The sign makes the real similitude factor positive. -/
theorem exists_harrisGram_of_localSimilitudes_of_globalNorm
    (m : DAlgˣ) (hm : (s) (m : DAlg) = (m : DAlg))
    (hr : ∃ (c : ℝˣ) (x : (ℝ ⊗[ℚ] DAlg)ˣ),
      (1 : ℝ) ⊗ₜ[ℚ] (m : DAlg) = algebraMap ℝ (ℝ ⊗[ℚ] DAlg) (c : ℝ) * x * (s).baseChange ℝ x)
    (hf : ∃ (c : Afˣ) (y : (Af ⊗[ℚ] DAlg)ˣ),
      (1 : Af) ⊗ₜ[ℚ] (m : DAlg) = algebraMap Af (Af ⊗[ℚ] DAlg) (c : Af) * y * (s).baseChange Af y)
    (z : Kˣ) (hnorm : harrisFieldNorm D (m : DAlg) = (z : K) * conjugation E K z) :
    ∃ (ε : ℚˣ) (w : DAlgˣ), scalarUnits ε * m = (s).units w * w := by
  obtain ⟨c, x, hx⟩ := hr
  obtain ⟨f, y, hy⟩ := hf
  let ε : ℚˣ := if 0 < (c : ℝ) then 1 else -1
  let u := scalarUnits ε * m
  have hεc : 0 < algebraMap ℚ ℝ (ε : ℚ) * (c : ℝ) := by
    by_cases h : 0 < (c : ℝ)
    · simp [ε, h]
    · have hneg : (c : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt h) c.ne_zero
      simpa [ε, h] using neg_pos.mpr hneg
  let p : LocallyStandardRegularForm s :=
    { unit := u
      symmetric := by
        change (s) (algebraMap ℚ DAlg (ε : ℚ) * (m : DAlg)) =
          algebraMap ℚ DAlg (ε : ℚ) * (m : DAlg)
        rw [AlgebraInvolution.apply_mul, hm, AlgebraInvolution.apply_algebraMap]
        exact (Algebra.commutes (ε : ℚ) (m : DAlg)).symm
      real_factor := by
        refine real_gram_of_positive_scalar s hεc x ?_
        change (1 : ℝ) ⊗ₜ[ℚ] (algebraMap ℚ DAlg (ε : ℚ) * (m : DAlg)) = _
        rw [tmul_scalar_mul, hx, _root_.map_mul]
        simp only [mul_assoc]
      finite_factor := by
        refine ⟨Units.map (algebraMap ℚ Af).toMonoidHom ε * f, y, ?_⟩
        change (1 : Af) ⊗ₜ[ℚ] (algebraMap ℚ DAlg (ε : ℚ) * (m : DAlg)) =
          algebraMap Af (Af ⊗[ℚ] DAlg) (algebraMap ℚ Af (ε : ℚ) * (f : Af)) * y * (s).baseChange Af y
        rw [tmul_scalar_mul, hy, _root_.map_mul]
        simp only [mul_assoc] }
  have hnormp : harrisFieldNorm D (p.unit : DAlg) =
      (algebraMap ℚ K (ε : ℚ)) ^ n * ((z : K) * conjugation E K z) := by
    change harrisFieldNorm D (algebraMap ℚ DAlg (ε : ℚ) * (m : DAlg)) = _
    rw [_root_.map_mul, IsScalarTower.algebraMap_apply ℚ K DAlg, harrisFieldNorm_scalar, hnorm]
  have hnormu : harrisFieldNorm D (p.unit : DAlg) = (z : K) * conjugation E K z := by
    rcases Nat.even_or_odd n with he | ho
    · by_cases hp : 0 < (c : ℝ)
      · simpa only [ε, ite_eq_left hp, Units.val_one, _root_.map_one, one_pow, one_mul] using hnormp
      · simpa only [ε, ite_eq_right hp, Units.val_neg, Units.val_one, _root_.map_neg, _root_.map_one,
          he.neg_one_pow, one_mul] using hnormp
    · by_cases hp : 0 < (c : ℝ)
      · simpa only [ε, ite_eq_left hp, Units.val_one, _root_.map_one, one_pow, one_mul] using hnormp
      · exfalso
        apply fieldNorm_ne_neg_norm D p z
        simpa only [ε, ite_eq_right hp, Units.val_neg, Units.val_one, _root_.map_neg, _root_.map_one,
          ho.neg_one_pow, neg_one_mul] using hnormp
  obtain ⟨w, hw⟩ := exists_harrisGram_isometry_of_globalNorm D p hnormu
  refine ⟨ε, (s).units w, Units.ext ?_⟩
  change (p.unit : DAlg) = (s) ((s) (w : DAlg)) * (s) (w : DAlg)
  rw [(s).involutive]
  exact hw

end Langlands.Shimura.PEL
