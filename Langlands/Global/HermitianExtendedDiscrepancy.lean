import Langlands.Global.HermitianExtendedWigner
import Langlands.Global.HermitianExtendedReduction

/-! # Theta discrepancy on the extended Wigner test class -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter Metric
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩
private local instance : ContinuousSMul Af F := IsModuleTopology.toContinuousSMul Af F
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : SigmaCompactSpace Z := inferInstance
private local instance : SigmaFinite (planeHaar e) := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : MeasurableNeg Z := ⟨continuous_neg.measurable⟩
private local instance : (planeHaar e).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (planeHaar e).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular _
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "G" => adelicPlaneIsometries θ c
local notation "Λ" => planeVectorLattice ι D
local notation "T" => adelicPlaneAction θ c
local notation "sd" => planeIsometryDomain θ c
local notation "P" => adelicPlanePairing θ c
local notation "Q" => adelicPlanePhase θ c
local notation "μ₀" => planeHaar e
local notation "FT" => phaseFourier μ₀ P
attribute [local instance] planeIsometriesOver_locallyCompact
private local instance : SecondCountableTopology G := by infer_instance
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
variable (μ : Measure (adelicPlaneIsometries θ c))
local notation "η" => μ.restrict (sd)
local notation "ξ" => planeThetaMeasure θ c μ

/-- Row bounds persist under changes of coordinates on the two factors. -/
theorem IsPlaneRowTest.split {e : Basis (Fin d) ℚ ((ι → D) × D × D)} {f : Z → ℂ}
    (hf : IsPlaneRowTest e f) (U : X ≃L[ℝ] X) (V : Xf ≃ₜ Xf) :
    IsPlaneRowTest e (fun x => f (U x.1, V x.2)) := by
  refine isPlaneRowTest_of_decay e (hf.1.comp (U.continuous.prodMap V.continuous)) ?_
  have h := hasTestDecay_of_planeRow e hf.2.2
  let C := max 1 ‖U.symm.toContinuousLinearMap‖
  unfold HasTestDecay at *
  refine h.pullback (fun t : Unit × Z => ((), U t.2.1, V t.2.2)) _ _ _ ?_
    (fun _ => le_rfl) C (le_max_left _ _) ?_
  · exact fun K hK => ⟨V ⁻¹' K,V.isCompact_preimage.mpr hK,fun _ h => h⟩
  intro t
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
    (U.symm.toContinuousLinearMap.le_opNorm (U t.2.1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))

include hc hu in
/-- Poisson summation after an adelic isometry, using row bounds for both functions. -/
theorem hasSum_planePoisson_isometry (f : Z → ℂ) (hf : IsPlaneWignerTest e θ c f) (g : G) :
    HasSum (fun γ : Λ => FT (f ∘ T g) γ) (∑' γ : Λ, f (T g γ)) := by
  let U := g.1.val.symm.toContinuousLinearEquiv
  let V : Xf ≃ₜ Xf := ⟨g.2.val.symm.toEquiv,
    IsModuleTopology.continuous_of_linearMap g.2.val.symm.toLinearMap,
    IsModuleTopology.continuous_of_linearMap g.2.val.toLinearMap⟩
  have hr : IsPlaneRowTest e (f ∘ T g) := hf.1.split U V
  have hF : IsPlaneRowTest e (FT (f ∘ T g)) := by
    have he : FT (f ∘ T g) = FT f ∘ T g := funext (phaseFourier_comp_isometry μ₀ P
      (T g).toHomeomorph.toMeasurableEquiv (measurePreserving_adelicPlaneAction e θ c hc hu g)
      (adelicPlanePairing_isometry θ c g) f)
    rw [he]
    exact hf.transform.split U V
  have hs : Summable fun γ : Λ => ‖FT (f ∘ T g) γ‖ := by
    simpa only [zero_add] using summable_planeVectorLattice_add e _ hF.2.2 0
  have h0 (x : Z) : P 0 x = 1 := by
    have h := adelicPlanePairing_add_left θ c 0 0 x
    rw [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  simpa only [sub_zero,h0,Circle.coe_one,mul_one,Function.comp_apply] using
    hasSum_planeShift e θ c hc hu _ hr.1 hr.2.1 hr.2.2 hs 0

include hc hu in
theorem quadraticPhaseSeries_planeWigner (f : Z → ℂ) (hf : IsPlaneWignerTest e θ c f) :
    quadraticPhaseSeries μ₀ Q (FT f) = quadraticPhaseSeries μ₀ Q f := by
  have hi := hf.1
  have hF := hf.transform.2.1
  have hs := summable_planeVectorLattice_add e _ hf.transform.2.2
  have hs' : Summable fun γ : Λ => ‖f γ‖ := by
    simpa only [zero_add] using summable_planeVectorLattice_add e _ hi.2.2 0
  refine quadraticPhaseSeries_fourier μ₀ P (planeVectorLattice ι D)
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (isAddFundamentalDomain_planeDomain e) f hi.2.1 hF (hasPhasePoisson_plane e θ c hc hu f hi hs)
    (planeHaar_planeDomain e) (adelicPlanePairing_lattice θ c) (adelicPlanePairing_separating θ c hc hu)
    ?_ hs' Q (frequencyInversion θ) ?_ (adelicPlanePhase_lattice θ c) ?_
  · intro γ
    exact (continuous_subtype_val.comp ((continuous_adelicPlanePairing θ c).comp
      (continuous_const.prodMk continuous_id))).measurable
  · intro t
    exact (continuous_subtype_val.comp (continuous_adelicPlanePhase θ c t)).measurable
  · intro t
    exact ⟨(continuousPlaneRight t.val).toHomeomorph.toMeasurableEquiv,
      measurePreserving_continuousPlaneRight e t.val,map_add (adelicPlaneRight (ι := ι) t.val),
      adelicPlaneRight_permutes (ι := ι) t.val,adelicPlanePhase_add θ c t,adelicPlanePhase_inversion θ c t⟩

section Summability
variable (ω : Measure (adelicPlaneSpace ι D))
omit [IsSimpleRing D] in
private theorem plane_overlap_mono {U V : AddSubgroup F} {C C' : ℝ} {m : ℕ} {f : Z → ℂ}
    (h : HasOverlapBound ω (planeDisplacements U ι) m C f) (hu : U ≤ V) (hc : C ≤ C') :
    HasOverlapBound ω (planeDisplacements V ι) m C' f := by
  exact ⟨fun z hz => h.1 z fun hx => hz ⟨fun i => hu (hx.1 i),hu hx.2.1,hu hx.2.2⟩,
    fun z => (h.2 z).trans hc⟩

include hc hu in
/-- Absolute summability for a Wigner test follows from overlap bounds
on both sides of inversion. -/
theorem summable_planePhaseIntegral_wigner [Nonempty ι] (hθ : θ.IsSecondKind)
    (hd : ∀ u : D, u ≠ 0 → IsUnit u) (f : Z → ℂ) (hf : IsPlaneWignerTest e θ c f) :
    Summable (planePhaseIntegral e θ c f) := by
  have hi := hf.1
  have hf' := hf.transform
  obtain ⟨U,hU,C,hC,ho⟩ := exists_plane_overlap e μ₀ f hi.2.2 hi.2.1 (finrank ℝ X + 1)
  obtain ⟨V,hV,C',_,ho'⟩ := exists_plane_overlap e μ₀ _ hf'.2.2 hf'.2.1 (finrank ℝ X + 1)
  have huv : IsCompact ((U ⊔ V : AddSubgroup F) : Set F) := by
    have he : ((U ⊔ V : AddSubgroup F) : Set F) = (U : Set F) + (V : Set F) := by
      ext x
      exact AddSubgroup.mem_sup
    rw [he]
    exact hU.add hV
  obtain ⟨δ,hδ,hgap⟩ := exists_graph_gap (U ⊔ V) huv
  have hg := hasGraphDecay_planePhaseIntegral e θ c (U ⊔ V) hθ huv hδ (le_max_of_le_left hC) f
    hi.1.measurable hi.2.1 hf'.1.measurable hf'.2.1 (hf.inversion hc hu)
    (plane_overlap_mono μ₀ ho le_sup_left (le_max_left C C'))
    (plane_overlap_mono μ₀ ho' le_sup_right (le_max_right C C'))
  exact (summable_of_graph_decay θ (U ⊔ V) hθ hd huv hδ (le_max_of_le_right (Real.sqrt_nonneg _))
    hgap _ hg).1
end Summability

variable [μ.IsHaarMeasure] (hξ : IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ))

include hc hu hξ in
theorem planeThetaDiscrepancy_wigner_fourier (f : Z → ℂ) (hf : IsPlaneWignerTest e θ c f) :
    planeThetaDiscrepancy e θ c μ (FT f) = planeThetaDiscrepancy e θ c μ f := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  let : IsFiniteMeasure (η) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact planeIsometryDomain_finite_of_theta θ c hc hu μ hξ⟩
  have hg := planeThetaMeasure_growth θ c μ hc hu hξ
  let : MeasurableSingletonClass Z := ⟨fun x => isClosed_singleton.measurableSet⟩
  exact integral_puncturedThetaMeasure_sub_series_fourier (Λ) (η)
    (fun g => (T g).toHomeomorph.toMeasurableEquiv)
    (fun γ => (continuous_adelicPlaneAction θ c γ).measurable) μ₀ P Q f
    (Eventually.of_forall fun g => ⟨measurePreserving_adelicPlaneAction e θ c hc hu g,
      adelicPlanePairing_isometry θ c g⟩)
    (Eventually.of_forall fun g => map_zero (T g))
    (Eventually.of_forall fun g => hasSum_planePoisson_isometry e θ c hc hu f hf g)
    (integrable_plane_of_growth e (ξ) hg f hf.1)
    (integrable_plane_of_growth _ (ξ) hg _ hf.transform)
    (quadraticPhaseSeries_planeWigner e θ c hc hu f hf)

/-- A measure realizes the phase series with the ambient quotient mass on
all Wigner tests. -/
def IsPlanePhaseMeasure (ρ : Measure Z) : Prop :=
  ∀ f, IsPlaneWignerTest e θ c f →
    (∫ x, f x ∂ρ) = (η).real univ • phaseIntegralSeries μ₀ Q f

variable {ρ : Measure (adelicPlaneSpace ι D)} (hρ : IsPlanePhaseMeasure e θ c μ ρ)

include hρ in
omit [IsSimpleRing D] [μ.IsHaarMeasure] in
theorem IsPlanePhaseMeasure.discrepancy {f : Z → ℂ} (hf : IsPlaneWignerTest e θ c f) :
    adelicPlaneDiscrepancy (ξ) ρ f = planeThetaDiscrepancy e θ c μ f := by
  rw [adelicPlaneDiscrepancy,hρ f hf,planeThetaDiscrepancy]

include hc hu hξ hρ in
theorem IsPlanePhaseMeasure.fourier {f : Z → ℂ} (hf : IsPlaneWignerTest e θ c f) :
    adelicPlaneDiscrepancy (ξ) ρ (FT f) = adelicPlaneDiscrepancy (ξ) ρ f := by
  rw [hρ.discrepancy e θ c μ (hf.fourier hc hu),hρ.discrepancy e θ c μ hf,
    planeThetaDiscrepancy_wigner_fourier e θ c μ hc hu hξ f hf]

include hc hu hξ hρ in
theorem IsPlanePhaseMeasure.levi (t : Dˣ) {f : Z → ℂ} (hf : IsPlaneWignerTest e θ c f)
    (ht : IsPlaneWignerTest e θ c (f ∘ adelicPlaneRight t)) :
    adelicPlaneDiscrepancy (ξ) ρ (f ∘ adelicPlaneRight t) = adelicPlaneDiscrepancy (ξ) ρ f := by
  rw [hρ.discrepancy e θ c μ ht,hρ.discrepancy e θ c μ hf,
    planeThetaDiscrepancy_levi e θ c μ hc hu hξ t f]

variable {r : ℕ}
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

variable (b : Basis (Fin r) ℚ (rationalLevels θ)) (hd : ∀ u : D, u ≠ 0 → IsUnit u)
local notation "M" => planeLevelMultiplier θ c b

include hc hu hd hρ in
theorem IsPlanePhaseMeasure.multiplier [Nonempty ι] (hθ : θ.IsSecondKind)
    (g : C(RowQuotient ℚ r, ℂ)) {f : Z → ℂ} (hf : IsPlaneWignerTest e θ c f)
    (hg : IsPlaneWignerTest e θ c (M g f)) :
    adelicPlaneDiscrepancy (ξ) ρ (M g f) = adelicPlaneDiscrepancy (ξ) ρ f * g (matrixQuotientMap 0) := by
  have h (p : Z → ℂ) (hp : IsPlaneWignerTest e θ c p) :=
    And.intro hp.1.2.1 (summable_planePhaseIntegral_wigner e θ c hc hu hθ hd p hp)
  have he : (∫ x, M g f x ∂ξ) = (∫ x, f x ∂ξ) * g (matrixQuotientMap 0) := by
    rw [← integral_mul_const]
    exact integral_congr_ae ((planeThetaMeasure_levelClass θ c μ hc hu b hd).mono fun x hx =>
      congrArg (fun y => f x * g y) hx)
  rw [hρ.discrepancy e θ c μ hg,hρ.discrepancy e θ c μ hf,planeThetaDiscrepancy,he,
    planePhaseIntegralSeries_multiplier e θ c b hd g f (h _ hf).1 (h _ hf).2 (h _ hg).1 (h _ hg).2,
    planeThetaDiscrepancy,sub_mul,smul_mul_assoc]

end Langlands.Global.WeilSiegel
