import Langlands.Global.GeneralLinearResidualCuspOrthogonality
import Langlands.Global.GeneralLinearResidualDatumLeviSlice
import Langlands.Automorphic.GeneralLinearBlockLeviPairingDetection
import Langlands.Global.AdelicBlockCompactAveragePairing
import Langlands.Global.AdelicSplitProfileLeviPairing

/-! # Orthogonality of Levi slices with a different cuspidal block -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily
open AdelicBlockEisensteinGeometry AdelicBlockDeterminantCharacter AdelicBlockParabolic AdelicBlockScalarSections
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open private datumCoefficient_on_blockQuotient from Langlands.Automorphic.GeneralLinearBlockLeviPairingDetection
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
  cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup cuspLeviTensorSmoothGroup cuspLeviTensorStableGroup
  cuspLeviTensorFormsGroup cuspLeviTensorRealizationGroup

private theorem integral_zero_of_fibre {b : ℕ} {Y : Fin (b + 1) → Type}
    [∀ j, MeasurableSpace (Y j)] (meas : ∀ j, Measure (Y j)) [∀ j, SigmaFinite (meas j)]
    (f : (∀ j, Y j) → ℂ) (i : Fin (b + 1))
    (h : ∀ y, ∫ t, f (i.insertNth t y) ∂meas i = 0) :
    ∫ x, f x ∂Measure.pi meas = 0 := by
  by_cases hf : Integrable f (Measure.pi meas)
  · let ν := Measure.pi (fun j => meas (i.succAbove j))
    let e := (MeasurableEquiv.piFinSuccAbove Y i).symm
    have he : MeasurePreserving e ((meas i).prod ν) (Measure.pi meas) :=
      (measurePreserving_piFinSuccAbove meas i).symm
    rw [← he.integral_comp']
    change (∫ x, (f ∘ e) x ∂(meas i).prod ν) = _
    rw [integral_prod_symm _ (he.integrable_comp_of_integrable hf)]
    change (∫ y, ∫ t, f (i.insertNth t y) ∂meas i ∂ν) = _
    simp only [h, integral_zero]
  · exact integral_undef hf

private theorem integral_zero_of_scaled_equiv {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {e : X ≃ᵐ Z} {m : Measure X} {m' : Measure Z} {c : ℝ≥0∞}
    (he : MeasurePreserving e m (c • m')) {f : Z → ℂ} (hf : ∫ z, f z ∂m' = 0) :
    ∫ x, f (e x) ∂m = 0 := by
  rw [he.integral_comp', integral_smul_measure, hf, smul_zero]

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r n b : ℕ}
local notation "GL₀" s => groupScheme (Fin (s + 1)) (CommRingCat.of F)

/-- Evaluation of a realized form on chosen norm-one quotient representatives. -/
def quotientCoefficient (R : CuspidalOperatorRealization F r) (v : R.Space)
    (t : NormOneRationalQuotient F (GL₀ r)) : ℂ :=
  R.realization.coefficientEvaluation F v (adelicHomeomorph F (r + 1) t.out.val)

section Slices
variable {d : Fin (b + 1) → ℕ} {hd : ∑ i, (d i + 1) = n} {S T : ∀ i, CuspidalOperatorRealization F (d i)}
local notation "B" => cuspidalDatumShape d hd
local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "fam" => family F n
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "l" => StandardParabolicFamily.l (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "leviMap" => AdelicGroupPoints.map F M G (l ≫ p)
local notation "Y" i => NormOneRationalQuotient F (GL₀ (d i))
local notation "μᵢ" i => normOneRationalQuotientHaarMeasure F (GL₀ (d i))
local notation "E" => blockLeviNormOneQuotientEquiv F (cuspidalDatumShape d hd)
local notation "L" => blockLeviAdelicEquiv F (cuspidalDatumShape d hd)

private theorem exists_quotientCoefficient {f : FullLevi F B → ℂ}
    (hf : f ∈ blockCoefficientSpan F d hd S) (i : Fin (b + 1)) (y : ∀ j, Y (i.succAbove j)) :
    ∃ v : (S i).Space, ∀ t : Y i,
      f (L ((E).symm (i.insertNth t y)).out.val) = quotientCoefficient (S i) v t := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, rfl⟩ := hf
    have he (z : ∀ j, Y j) : blockCoefficientProduct F d hd S v (L ((E).symm z).out.val) =
        ∏ j, quotientCoefficient (S j) (v j) (z j) := by
      unfold blockCoefficientProduct
      refine Finset.prod_congr rfl fun j _ => ?_
      have h := datumCoefficient_on_blockQuotient F d hd S v ((E).symm z) j
      rw [MeasurableEquiv.apply_symm_apply] at h
      exact h.symm
    let c := ∏ j, quotientCoefficient (S (i.succAbove j)) (v (i.succAbove j)) (y j)
    refine ⟨c • v i, fun t => ?_⟩
    rw [he, i.prod_univ_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    unfold quotientCoefficient
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  | zero =>
    refine ⟨0, fun t => ?_⟩
    rw [quotientCoefficient, map_zero]
    rfl
  | add f g _ _ hf hg =>
    obtain ⟨v, hv⟩ := hf
    obtain ⟨w, hw⟩ := hg
    refine ⟨v + w, fun t => ?_⟩
    rw [Pi.add_apply, hv, hw]
    unfold quotientCoefficient
    rw [map_add, Pi.add_apply]
  | smul c f _ hf =>
    obtain ⟨v, hv⟩ := hf
    refine ⟨c • v, fun t => ?_⟩
    rw [Pi.smul_apply, hv]
    unfold quotientCoefficient
    rw [map_smul, Pi.smul_apply]

omit [CompactSpace (AdeleQuotient F)] in
private theorem slice_eq_normalized (φ : AdelicGL F n → ℂ) (k : standardCompactPoints F n)
    (m : normOneSubgroup F M) :
    (φ ∘ adelicHomeomorph F n) (leviMap m.val * k.val) =
      normalizedSlice F B φ (compactPointsMatrix F k) (L m.val) := by
  have hm : ∀ i, determinantNorm F ((B).size i) (leviPointsHom B m.val i) = 1 :=
    (mem_normOneSubgroup_iff_blockDeterminantNorm F B m.val).mp m.property
  have h1 : (leviHalfCharacter F B (L m.val) : ℂ) = 1 := by
    change (leviHalfCharacter F B (leviPointsHom B m.val) : ℂ) = 1
    simp only [coe_leviHalfCharacter, leviCharacter_apply, hm, one_pow, div_one, Finset.prod_const_one,
      Units.val_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one]
  rw [normalizedSlice, h1, inv_one, one_mul]
  exact congrArg φ (by rw [map_mul, ← leviEmbedding_leviPointsHom (F := F) B m.val]; rfl)

set_option maxHeartbeats 9500000 in
private theorem inducingLeviPairingAt_zero_succ
    {φ ψ : AdelicGL F n → ℂ} (hφ : IsCuspidalDatumSection d hd T φ)
    (hψ : IsCuspidalDatumSection d hd S ψ) (i : Fin (b + 1))
    (hS : IsTrivialOnSplitCentre (S i)) (hT : IsTrivialOnSplitCentre (T i))
    (hne : (S i).isoClass ≠ (T i).isoClass) (k : standardCompactPoints F n) :
    (fam).inducingLeviPairingAt J (φ ∘ adelicHomeomorph F n) (ψ ∘ adelicHomeomorph F n) k.val = 0 := by
  let ν (j : Fin (b + 1)) := μᵢ j
  let U (g : AdelicGL F n → ℂ) := normalizedSlice F B g (compactPointsMatrix F k)
  let p₀ (z : ∀ j, Y j) := L ((E).symm z).out.val
  let f (z : ∀ j, Y j) := U φ (p₀ z) * conj (U ψ (p₀ z))
  have hprod : ∫ z, f z ∂Measure.pi ν = 0 := by
    refine integral_zero_of_fibre ν f i ?_
    intro y
    obtain ⟨v, hv⟩ := exists_quotientCoefficient (f := U ψ) (S := S)
      (hψ.2.2.2.2 (compactPointsMatrix F k)) i y
    obtain ⟨w, hw⟩ := exists_quotientCoefficient (f := U φ) (S := T)
      (hφ.2.2.2.2 (compactPointsMatrix F k)) i y
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
      (normOneRationalPairing_eq_zero (S i) (T i) hS hT hne v w)
    change U φ (L ((E).symm (i.insertNth t y)).out.val) *
      conj (U ψ (L ((E).symm (i.insertNth t y)).out.val)) = _
    rw [hv, hw, mul_comm]
    rfl
  obtain ⟨c, _, hc⟩ := blockLeviNormOneProductMeasure F B
  have he : MeasurePreserving E (normOneRationalQuotientHaarMeasure F M)
      ((c : ℝ≥0∞) • Measure.pi ν) := ⟨(E).measurable, hc⟩
  have hf := integral_zero_of_scaled_equiv he hprod
  unfold inducingLeviPairingAt leviPairing
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) hf
  unfold leviPairingIntegrand f p₀ U
  rw [MeasurableEquiv.symm_apply_apply]
  exact congrArg₂ (· * ·) (slice_eq_normalized φ k q.out)
    (congrArg (starRingEnd ℂ) (slice_eq_normalized ψ k q.out))

end Slices

/-- One different block class suffices for orthogonality of compact slices. -/
theorem inducingLeviPairingAt_zero {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = n}
    {S T : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ ψ : AdelicGL F n → ℂ} (hφ : IsCuspidalDatumSection d hd T φ)
    (hψ : IsCuspidalDatumSection d hd S ψ) (i : Fin b)
    (hS : IsTrivialOnSplitCentre (S i)) (hT : IsTrivialOnSplitCentre (T i))
    (hne : (S i).isoClass ≠ (T i).isoClass) (k : standardCompactPoints F n) :
    (family F n).inducingLeviPairingAt (blockIndex F n (cuspidalDatumShape d hd))
      (φ ∘ adelicHomeomorph F n) (ψ ∘ adelicHomeomorph F n) k.val = 0 := by
  cases b with
  | zero => exact Fin.elim0 i
  | succ b => exact inducingLeviPairingAt_zero_succ hφ hψ i hS hT hne k

end Langlands.Global.GeneralLinearResidual
