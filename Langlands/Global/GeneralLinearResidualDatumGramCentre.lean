import Langlands.Global.GeneralLinearResidualDatumGramParameter
import Langlands.Global.GeneralLinearResidualIntervalCentreGeometry

/-! # Singleton interval centres on the Gram contour -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "pJ" => StandardParabolicFamily.p (family F N) J
local notation "hK" => isIwasawaCompact_p F N J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "Y" => (Fin b → ℝ)
local notation "X[" m "]" => (Fin m → ℝ)
local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "B" => cuspidalDatumShape d hd

/-- The centre space when each block forms its own interval. -/
abbrev DatumCentreSpace := IntervalCentreSpace (fun _ : Fin b => 1) (fun i => d i + 1)

private theorem centre_pairing (x : DatumCentreSpace d) (y : Y) :
    (∑ i, x.val i * datumCentreMap d y i) = ∑ i, x.val i * y i := by
  have hx := LinearMap.mem_ker.mp x.property
  simp only [intervalCentreForm_apply, one_mul] at hx
  let c := (∑ i, y i) / ∑ i, ((d i + 1 : ℕ) : ℝ)
  change (∑ i, x.val i * (y i - c * ((d i + 1 : ℕ) : ℝ))) = _
  simp only [mul_sub, Finset.sum_sub_distrib]
  have he (i : Fin b) : x.val i * (c * ((d i + 1 : ℕ) : ℝ)) =
      c * (((d i + 1 : ℕ) : ℝ) * x.val i) := by ring
  simp only [he, ← Finset.mul_sum, hx, mul_zero, sub_zero]

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- The transpose of the source lift in real coordinates. -/
def sourceReal : X[C.m] →ₗ[ℝ] Y where
  toFun σ i := ∑ j, σ j * C.H (Pi.single i 1) j
  map_add' σ τ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r σ := by ext; simp [mul_assoc, Finset.mul_sum]

theorem source_eq (σ t : X[C.m]) (i : Fin b) :
    C.source σ t i = (C.sourceReal σ i : ℂ) + ((2 * Real.pi * C.sourceReal t i : ℝ) : ℂ) * Complex.I := by
  simp only [source, datumMellinExponent, shiftedHeightParameter, sourceReal, LinearMap.coe_mk,
    AddHom.coe_mk, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sourceReal_mem (σ : X[C.m]) : C.sourceReal σ ∈ DatumCentreSpace d := by
  rw [LinearMap.mem_ker, intervalCentreForm_apply]
  have h := congrArg Complex.re (C.source_centred σ 0)
  simp only [source_eq, map_zero, Pi.zero_apply, mul_zero, Complex.ofReal_zero, zero_mul,
    add_zero, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h
  simpa only [one_mul, mul_comm] using h

theorem sourceReal_injective : Function.Injective C.sourceReal := by
  intro u v huv
  have h : C.source u 0 = C.source v 0 := by
    funext i
    rw [C.source_eq, C.source_eq, huv]
  have hp := C.point_eq u 0
  rw [h, ← C.point_eq] at hp
  simp only [point, map_zero, add_zero] at hp
  have hreal (x : RealCharacterParameter F P) : parameterRealPart F P (realToComplexParameter P x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul t χ => simp [realToComplexParameter_tmul]
    | add x y hx hy => simp [hx, hy]
  exact C.inj ((hreal _).symm.trans ((congrArg (parameterRealPart F P) hp).trans (hreal _)))

theorem sourceReal_onto (x : DatumCentreSpace d) : ∃ σ, C.sourceReal σ = x.val := by
  let l : V[C.m] →ₗ[ℝ] ℝ := ∑ i, x.val i • (LinearMap.proj i).comp C.Φ
  let e (j : Fin C.m) : V[C.m] := WithLp.toLp 2 (Pi.single j 1)
  have hl (z : V[C.m]) : ∑ j, l (e j) * z j = l z := by
    have he : ∑ j, z j • e j = z := by
      ext k
      simp [e, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    simp only [mul_comm (l _), ← smul_eq_mul, ← map_smul, ← map_sum, he]
  refine ⟨fun j => l (e j), ?_⟩
  funext i
  change ∑ j, l (e j) * C.H (Pi.single i 1) j = x.val i
  rw [hl]
  simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rw [← LinearMap.comp_apply, C.liftH, centre_pairing]
  simp [Pi.single_apply]

/-- Real parts of the source contour parametrize all centred singleton tuples. -/
def centreEquiv : X[C.m] ≃ₗ[ℝ] DatumCentreSpace d :=
  LinearEquiv.ofBijective (C.sourceReal.codRestrict _ C.sourceReal_mem) (by
    refine ⟨fun u v h => C.sourceReal_injective (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨σ, hσ⟩ := C.sourceReal_onto x
    exact ⟨σ, Subtype.ext hσ⟩)

/-- The Fourier scale is included in the change of imaginary coordinates. -/
def imaginaryEquiv : X[C.m] ≃ₗ[ℝ] DatumCentreSpace d :=
  C.centreEquiv.trans (LinearEquiv.smulOfNeZero ℝ (DatumCentreSpace d) (2 * Real.pi : ℝ) (by positivity))

theorem source_eq_centres (σ t : X[C.m]) (i : Fin b) :
    C.source σ t i = ((C.centreEquiv σ).val i : ℂ) + ((C.imaginaryEquiv t).val i : ℂ) * Complex.I :=
  C.source_eq σ t i

/-- Lebesgue measure in the imaginary chart becomes a fixed positive multiple
of any additive Haar measure on the singleton centre space. -/
theorem integral_imaginaryEquiv (μ₀ : Measure (DatumCentreSpace d)) [μ₀.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : X[C.m] → ℂ,
      (∫ t, f t) = c • ∫ y, f (C.imaginaryEquiv.symm y) ∂μ₀ := by
  let e := C.imaginaryEquiv.toContinuousLinearEquiv
  let ν₀ := Measure.map e volume
  have : ν₀.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  obtain ⟨c, hc, hν₀⟩ : ∃ c : ℝ≥0, 0 < c ∧ ν₀ = c • μ₀ :=
    ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c, hc, fun f => ?_⟩
  let m := e.toHomeomorph.toMeasurableEquiv
  calc
    _ = ∫ y, f (m.symm y) ∂ν₀ := by
      change _ = ∫ y, f (m.symm y) ∂Measure.map m volume
      rw [integral_map_equiv]
      simp
    _ = _ := by rw [hν₀, integral_smul_nnreal_measure]; rfl

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
