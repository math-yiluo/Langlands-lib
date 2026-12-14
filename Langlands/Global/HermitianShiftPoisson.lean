import Langlands.Global.HermitianFramePoisson

/-! # Poisson summation with independent translations and modulations -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {d : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩
private local instance : MeasurableSpace (RowQuotient ℚ d) := borel _
private local instance : BorelSpace (RowQuotient ℚ d) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ d) :=
  inferInstanceAs (T2Space (Fin 1 → Fin d → AdeleQuotient ℚ))

local notation "ψ₀" => standardCharacter ℚ

/-- Evaluate the Fourier series of a periodization at an arbitrary negative shift. -/
theorem hasSum_rowShift (f : RowVector ℚ d → ℂ) (hc : Continuous f)
    (hi : Integrable f (rectangleMeasure ℚ 1 d)) (hd : IsRowDominated ℚ d f)
    (hs : Summable fun C => ‖fourierTransform ℚ d ψ₀ f (ratRow ℚ d C)‖) (x : RowVector ℚ d) :
    HasSum (fun C => fourierTransform ℚ d ψ₀ f (ratRow ℚ d C) * pairingCharacter ℚ ψ₀ d C x)
      (∑' C, f (ratRow ℚ d C - x)) := by
  have := matrixQuotientHaar_isAddHaarMeasure ℚ 1 d
  have hcoeff := fourierCoeff_quotientPeriodization ℚ d ψ₀ standardCharacter_standard hc hi hd
  have hsum : Summable fun C => ‖fourierCoeff (matrixQuotientHaar ℚ 1 d)
      (quotientCharacter ℚ ψ₀ standardCharacter_standard d) (quotientPeriodization ℚ d f hc hd) C‖ := by
    simp_rw [hcoeff]
    exact (Equiv.neg (RatRow ℚ d)).summable_iff.mpr hs
  have h := hasSum_fourierCoeff (matrixQuotientHaar ℚ 1 d)
    (isCharacterFamily_quotientCharacter ℚ ψ₀ standardCharacter_standard d)
    (quotientCharacter_separates ℚ ψ₀ standardCharacter_standard d)
    (integral_quotientCharacter ℚ ψ₀ standardCharacter_standard d)
    (quotientPeriodization ℚ d f hc hd) hsum (matrixQuotientMap (-x))
  have he (C : RatRow ℚ d) : pairingCharacter ℚ ψ₀ d (-C) (-x) = pairingCharacter ℚ ψ₀ d C x := by
    simp only [pairingCharacter, Matrix.neg_apply, map_neg, neg_mul_neg]
  have h' := (Equiv.neg (RatRow ℚ d)).hasSum_iff.mpr h
  simpa only [Function.comp_def, Equiv.neg_apply, hcoeff, neg_neg, quotientCharacter_mk, he,
    quotientPeriodization_mk, periodization, sub_eq_add_neg] using h'

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    (b : Basis (Fin d) ℚ (B × B × B)) (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
    (ha : IsUnit (a : B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : SecondCountableTopology Bf := by
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  let h : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
    ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
      IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩
  exact h.secondCountableTopology

local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P

private theorem frameFrequency_pairing (x : Z) (γ : frameLattice B) :
    pairingCharacter ℚ ψ₀ d (frameFrequencyIndex b σ a ha γ) (frameRow b x) = (P x γ : ℂ) := by
  obtain ⟨y, rfl⟩ := frameLatticeEquiv.surjective γ
  rw [frameLatticeEquiv_apply, frameRow_pairing b σ a ha]
  simp [frameFrequencyIndex]

include ha in
theorem hasSum_frameShift (f : Z → ℂ) (hc : Continuous f) (hi : Integrable f (frameHaar b))
    (hd : IsRowDominated ℚ d (frameRowTest b f))
    (hs : Summable fun γ : frameLattice B => ‖F f γ‖) (x : Z) :
    HasSum (fun γ : frameLattice B => F f γ * (P x γ : ℂ))
      (∑' γ : frameLattice B, f ((γ : Z) - x)) := by
  let E := frameFrequencyIndex b σ a ha
  have hsum : Summable fun C => ‖fourierTransform ℚ d ψ₀ (frameRowTest b f) (ratRow ℚ d C)‖ := by
    apply E.summable_iff.mp
    exact hs.congr fun γ => congrArg norm (frameRowTest_fourier b σ a ha f γ).symm
  have h := hasSum_rowShift (frameRowTest b f) (hc.comp (frameRow b).symm.continuous)
    ((integrable_frameRowTest_iff b f).mpr hi) hd hsum (frameRow b x)
  rw [← (frameRowIndex b).tsum_eq (fun C => frameRowTest b f (ratRow ℚ d C - frameRow b x))] at h
  simp only [← frameRow_lattice, ← map_sub, frameRowTest, Function.comp_apply,
    ContinuousAddEquiv.symm_apply_apply] at h
  refine (E.hasSum_iff.mpr h).congr_fun fun γ => ?_
  exact congrArg₂ (· * ·) (frameRowTest_fourier b σ a ha f γ).symm (frameFrequency_pairing b σ a ha x γ).symm

/-- The analytic conditions for evaluating a periodization at an arbitrary point. -/
def IsFrameRowTest (f : Z → ℂ) : Prop :=
  Continuous f ∧ Integrable f (frameHaar b) ∧ IsRowDominated ℚ d (frameRowTest b f)

omit [IsSimpleRing B] in
theorem isFrameRowTest_of_schwartzBruhat (f : Z → ℂ) (hf : frameRowTest b f ∈ schwartzBruhat ℚ d) :
    IsFrameRowTest b f := by
  obtain ⟨hc, hi, hd⟩ := schwartzBruhat_properties ℚ d hf
  refine ⟨?_, (integrable_frameRowTest_iff b f).mp hi, hd⟩
  simpa only [frameRowTest, Function.comp_def, ContinuousAddEquiv.symm_apply_apply] using
    hc.comp (show Continuous (frameRow b) from (frameRow b).continuous)

private theorem continuous_section {X : Type} [TopologicalSpace X] (p : X → X → Circle)
    (hp : Continuous fun z : X × X => p z.1 z.2) (y : X) : Continuous fun x => (p x y : ℂ) := by
  have he : Continuous fun x : X => (x, y) := continuous_id.prodMk continuous_const
  exact continuous_subtype_val.comp (hp.comp he)

omit [IsSimpleRing B] in
theorem isFrameRowTest_modulation (f : Z → ℂ) (hf : IsFrameRowTest b f) (y : Z) :
    IsFrameRowTest b (phaseModulation P f y) := by
  have hc := continuous_section P (continuous_adelicFramePairing σ a) y
  have hm : Continuous fun x => (P ((frameRow b).symm x) y : ℂ) :=
    hc.comp (frameRow b).symm.continuous
  refine ⟨hf.1.mul hc, (integrable_frameRowTest_iff b _).mp ?_, ?_⟩
  · exact ((integrable_frameRowTest_iff b f).mpr hf.2.1).mul_bdd (c := 1)
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (Circle.norm_coe _).le)
  · obtain ⟨c, hn, hs, hd⟩ := hf.2.2
    refine ⟨c, hn, fun x hx => hs x (fun h => hx (by
      change frameRowTest b f x * _ = 0
      rw [h, zero_mul])), fun n => ?_⟩
    obtain ⟨C, hC⟩ := hd n
    exact ⟨C, fun x => by
      simpa only [frameRowTest, Function.comp_apply, phaseModulation, norm_mul, Circle.norm_coe,
        mul_one] using hC x⟩

include ha in
theorem hasSum_framePoisson_of_rowTests (f : Z → ℂ) (hf : IsFrameRowTest b f)
    (hF : IsRowDominated ℚ d (frameRowTest b (F f))) :
    HasSum (fun γ : frameLattice B => F f γ) (∑' γ : frameLattice B, f γ) := by
  have hs : Summable fun γ : frameLattice B => ‖F f γ‖ := by
    simpa only [zero_add] using summable_frameLattice_add b (F f) hF 0
  have h0 (x : Z) : P 0 x = 1 := by
    have h := adelicFramePairing_add_left σ a 0 0 x
    rw [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  simpa only [sub_zero, h0, Circle.coe_one, mul_one] using
    hasSum_frameShift b σ a ha f hf.1 hf.2.1 hf.2.2 hs 0

include ha in
/-- Translating the modulation is handled by evaluating its periodization at
the negative shift. On the frequency side only a shifted absolute sum occurs. -/
theorem hasPhasePoisson_frame (f : Z → ℂ) (hf : IsFrameRowTest b f)
    (hF : IsRowDominated ℚ d (frameRowTest b (F f))) :
    HasPhasePoisson (frameHaar b) P (frameLattice B) f := by
  intro x y
  let g := phaseModulation P f y
  have hg := isFrameRowTest_modulation b σ a f hf y
  have hs : Summable fun γ : frameLattice B => ‖F g γ‖ := by
    simpa only [g, phaseFourier_phaseModulation (frameHaar b) P
      (adelicFramePairing_add_right σ a)] using summable_frameLattice_add b (F f) hF y
  have h := hasSum_frameShift b σ a ha g hg.1 hg.2.1 hg.2.2 hs x
  refine HasSum.tsum_eq (h.congr_fun fun γ => ?_)
  change F (fun z => g (z - x)) γ = F g γ * (P x γ : ℂ)
  unfold phaseFourier
  rw [← integral_add_left_eq_self (μ := frameHaar b) (fun z => g (z - x) * (P z γ : ℂ)) x,
    ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [add_sub_cancel_left, adelicFramePairing_add_left, Circle.coe_mul]
    ring

include ha in
theorem quadraticPhaseSeries_frameHaar (f : Z → ℂ) (hf : IsFrameRowTest b f)
    (hF : IsFrameRowTest b (F f)) :
    quadraticPhaseSeries (frameHaar b) (adelicFramePhase σ a) (F f) =
      quadraticPhaseSeries (frameHaar b) (adelicFramePhase σ a) f := by
  refine quadraticPhaseSeries_adelicFrame_fourier σ a ha (frameHaar b)
    (isAddFundamentalDomain_frameDomain b) (frameHaar_frameDomain b) f hf.2.1 hF.2.1 ?_
    (hasPhasePoisson_frame b σ a ha f hf hF.2.2)
  simpa only [zero_add] using summable_frameLattice_add b f hf.2.2 0

end Langlands.Global.WeilSiegel
