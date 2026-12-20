import Langlands.Global.HermitianPlanePoisson
import Langlands.Global.HermitianShiftPoisson

/-! # Shifted Poisson summation and inversion for the extended Hermitian space -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct ComplexConjugate

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D

private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space A := (planeCoefficientCoordinates (D := D) ℝ).symm.t2Space
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology A :=
  (planeCoefficientCoordinates (D := D) ℝ).secondCountableTopology
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩
private local instance : MeasurableAdd Z :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩

variable [IsSimpleRing D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
  (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
local notation "P" => adelicPlanePairing θ c
local notation "T" => phaseFourier (planeHaar e) P
local notation "μ₀" => planeHaar e
local notation "ψ₀" => standardCharacter ℚ

private theorem planeFrequency_pairing (x : Z) (γ : planeVectorLattice ι D) :
    pairingCharacter ℚ ψ₀ d (planeFrequencyIndex e θ c hc hu γ) (planeRow e x) = (P x γ : ℂ) := by
  obtain ⟨y, rfl⟩ := planeVectorLatticeEquiv.surjective γ
  rw [planeVectorLatticeEquiv_apply, planeRow_pairing θ c e hc hu]
  simp [planeFrequencyIndex]

include hc hu in
theorem hasSum_planeShift (f : Z → ℂ) (hcont : Continuous f) (hi : Integrable f (planeHaar e))
    (hd : IsRowDominated ℚ d (planeRowTest e f))
    (hs : Summable fun γ : planeVectorLattice ι D => ‖T f γ‖) (x : Z) :
    HasSum (fun γ : planeVectorLattice ι D => T f γ * (P x γ : ℂ))
      (∑' γ : planeVectorLattice ι D, f ((γ : Z) - x)) := by
  let E := planeFrequencyIndex e θ c hc hu
  have hsum : Summable fun C => ‖fourierTransform ℚ d ψ₀ (planeRowTest e f) (ratRow ℚ d C)‖ := by
    apply E.summable_iff.mp
    exact hs.congr fun γ => congrArg norm (planeRowTest_fourier e θ c hc hu f γ).symm
  have h := hasSum_rowShift (planeRowTest e f) (hcont.comp (planeRow e).symm.continuous)
    ((integrable_planeRowTest_iff e f).mpr hi) hd hsum (planeRow e x)
  rw [← (planeRowIndex e).tsum_eq (fun C => planeRowTest e f (ratRow ℚ d C - planeRow e x))] at h
  simp only [← planeRow_lattice, ← map_sub, planeRowTest, Function.comp_apply,
    ContinuousAddEquiv.symm_apply_apply] at h
  refine (E.hasSum_iff.mpr h).congr_fun fun γ => ?_
  exact congrArg₂ (· * ·) (planeRowTest_fourier e θ c hc hu f γ).symm (planeFrequency_pairing e θ c hc hu x γ).symm

/-- The analytic conditions for evaluating a periodization at an arbitrary point. -/
def IsPlaneRowTest (f : Z → ℂ) : Prop :=
  Continuous f ∧ Integrable f (planeHaar e) ∧ IsRowDominated ℚ d (planeRowTest e f)

omit [IsSimpleRing D] in
theorem isPlaneRowTest_of_schwartzBruhat (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    IsPlaneRowTest e f := by
  obtain ⟨hc, hi, hd⟩ := schwartzBruhat_properties ℚ d hf
  refine ⟨?_, (integrable_planeRowTest_iff e f).mp hi, hd⟩
  simpa only [planeRowTest, Function.comp_def, ContinuousAddEquiv.symm_apply_apply] using
    hc.comp (show Continuous (planeRow e) from (planeRow e).continuous)

private theorem continuous_plane_section {X : Type} [TopologicalSpace X] (p : X → X → Circle)
    (hp : Continuous fun z : X × X => p z.1 z.2) (y : X) : Continuous fun x => (p x y : ℂ) := by
  have he : Continuous fun x : X => (x, y) := continuous_id.prodMk continuous_const
  exact continuous_subtype_val.comp (hp.comp he)

omit [IsSimpleRing D] in
theorem isPlaneRowTest_modulation (f : Z → ℂ) (hf : IsPlaneRowTest e f) (y : Z) :
    IsPlaneRowTest e (phaseModulation P f y) := by
  have hc := continuous_plane_section P (continuous_adelicPlanePairing θ c) y
  have hm : Continuous fun x => (P ((planeRow e).symm x) y : ℂ) :=
    hc.comp (planeRow e).symm.continuous
  refine ⟨hf.1.mul hc, (integrable_planeRowTest_iff e _).mp ?_, ?_⟩
  · exact ((integrable_planeRowTest_iff e f).mpr hf.2.1).mul_bdd (c := 1)
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (Circle.norm_coe _).le)
  · obtain ⟨c, hn, hs, hd⟩ := hf.2.2
    refine ⟨c, hn, fun x hx => hs x (fun h => hx (by
      change planeRowTest e f x * _ = 0
      rw [h, zero_mul])), fun n => ?_⟩
    obtain ⟨C, hC⟩ := hd n
    exact ⟨C, fun x => by
      simpa only [planeRowTest, Function.comp_apply, phaseModulation, norm_mul, Circle.norm_coe,
        mul_one] using hC x⟩

include hc hu in
/-- Translating the modulation is handled by evaluating its periodization at
the negative shift. On the frequency side only a shifted absolute sum occurs. -/
theorem hasPhasePoisson_plane (f : Z → ℂ) (hf : IsPlaneRowTest e f)
    (hsum : ∀ y : Z, Summable fun γ : planeVectorLattice ι D => ‖T f (y + γ)‖) :
    HasPhasePoisson (planeHaar e) P (planeVectorLattice ι D) f := by
  intro x y
  let g := phaseModulation P f y
  have hg := isPlaneRowTest_modulation e θ c f hf y
  have hs : Summable fun γ : planeVectorLattice ι D => ‖T g γ‖ := by
    simpa only [g, phaseFourier_phaseModulation (planeHaar e) P
      (adelicPlanePairing_add_right θ c)] using hsum y
  have h := hasSum_planeShift e θ c hc hu g hg.1 hg.2.1 hg.2.2 hs x
  refine HasSum.tsum_eq (h.congr_fun fun γ => ?_)
  change T (fun z => g (z - x)) γ = T g γ * (P x γ : ℂ)
  unfold phaseFourier
  rw [← integral_add_left_eq_self (μ := planeHaar e) (fun z => g (z - x) * (P z γ : ℂ)) x,
    ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [add_sub_cancel_left, adelicPlanePairing_add_left, Circle.coe_mul]
    ring

include hc hu in
theorem integral_planeFourier (f : Z → ℂ) (hf : IsPlaneRowTest e f) (hF : Integrable (T f) μ₀)
    (hsum : ∀ y : Z, Summable fun γ : planeVectorLattice ι D => ‖T f (y + γ)‖) :
    (∫ x, T f x ∂planeHaar e) = f 0 := by
  have h := hasPhasePoisson_plane e θ c hc hu f hf hsum
  refine integral_phaseFourier_eq_zero_eval (planeHaar e) P (planeVectorLattice ι D)
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (adelicPlanePairing_lattice θ c) (adelicPlanePairing_separating θ c hc hu)
    (isAddFundamentalDomain_planeDomain e) (planeHaar_planeDomain e) ?_ f hF ?_
    (fun y => by simpa only [sub_zero] using h 0 y)
  · intro γ
    exact (continuous_subtype_val.comp ((continuous_adelicPlanePairing θ c).comp
      (continuous_const.prodMk continuous_id))).measurable
  · simpa only [zero_add] using summable_planeVectorLattice_add e f hf.2.2 0

/-- Translation with the sign giving the inverse Fourier kernel. -/
def shiftedPlaneTest (f : Z → ℂ) (x z : Z) := f (x + z)

omit [IsSimpleRing D] in
theorem fourier_shiftedPlaneTest (f : Z → ℂ) (x y : Z) :
    T (shiftedPlaneTest f x) y = T f y * conj (P x y : ℂ) := by
  unfold phaseFourier
  rw [← integral_add_left_eq_self (μ := μ₀) (fun z => f z * (P z y : ℂ)) x,
    ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [shiftedPlaneTest, adelicPlanePairing_add_left, Circle.coe_mul]
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]

private theorem continuous_plane_pairing_section {W : Type} [TopologicalSpace W] (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) (x : W) : Continuous fun y => (p x y : ℂ) :=
  continuous_subtype_val.comp (hp.comp (continuous_const.prodMk continuous_id))

include hc hu in
theorem planeFourier_inversion (f : Z → ℂ) (hf : IsPlaneRowTest e f)
    (hF : Integrable (T f) μ₀)
    (hsum : ∀ y : Z, Summable fun γ : planeVectorLattice ι D => ‖T f (y + γ)‖) (x : Z) :
    (∫ y, T f y * conj (P x y : ℂ) ∂μ₀) = f x := by
  have h := hasPhasePoisson_plane e θ c hc hu f hf hsum
  simp_rw [← fourier_shiftedPlaneTest e θ c f x]
  have he : shiftedPlaneTest f x 0 = f x := by simp [shiftedPlaneTest]
  refine Eq.trans ?_ he
  refine integral_phaseFourier_eq_zero_eval μ₀ P (planeVectorLattice ι D)
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (adelicPlanePairing_lattice θ c) (adelicPlanePairing_separating θ c hc hu)
    (isAddFundamentalDomain_planeDomain e) (planeHaar_planeDomain e) ?_
    _ ?_ (summable_planeVectorLattice_add e f hf.2.2 x) ?_
  · intro γ
    exact (continuous_plane_pairing_section P (continuous_adelicPlanePairing θ c) γ).measurable
  · have hc := continuous_plane_pairing_section P (continuous_adelicPlanePairing θ c) x
    have he' : T (shiftedPlaneTest f x) = fun y => T f y * conj (P x y : ℂ) :=
      funext (fourier_shiftedPlaneTest e θ c f x)
    rw [he']
    apply hF.norm.mono' (hF.aestronglyMeasurable.mul (Complex.continuous_conj.comp hc).aestronglyMeasurable)
    exact ae_of_all _ fun y => by simp
  · intro y
    let g := phaseModulation P (shiftedPlaneTest f x) y
    have hg : (fun z => phaseModulation P f y (z - -x)) = fun z => g z * (P x y : ℂ) := by
      funext z
      simp only [g, phaseModulation, shiftedPlaneTest, sub_neg_eq_add, add_comm z x,
        adelicPlanePairing_add_left, Circle.coe_mul]
      ring
    have hp := h (-x) y
    dsimp only at hp
    rw [hg] at hp
    have hpt (z : Z) : phaseModulation P f y (z - -x) = g z * (P x y : ℂ) := congrFun hg z
    simp_rw [hpt] at hp
    have he' : T (fun z => g z * (P x y : ℂ)) = fun z => T g z * (P x y : ℂ) := by
      funext z
      unfold phaseFourier
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [he', tsum_mul_right, tsum_mul_right] at hp
    exact mul_right_cancel₀ (Circle.coe_ne_zero _) hp

end Langlands.Global.WeilSiegel
