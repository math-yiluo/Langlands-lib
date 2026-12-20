import Langlands.Global.HermitianPlaneTheta
import Langlands.Global.HermitianLeviSeries

/-! # Right multiplication and level multipliers on the extended Hermitian space -/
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
open Langlands.Algebra
section Scalar
variable {ι D R : Type} [Fintype ι] [Ring D] [CommRing R] [Algebra R D]
    (σ : AlgebraInvolution R D) (c : ι → D) (hu : ∀ i, IsUnit (c i))
local notation "V" => ((ι → D) × D × D)
local notation "P" => extendedFramePair σ c

include hu in
theorem extendedFramePair_separates (x y : V) (h : ∀ z, P z x = P z y) : x = y := by
  refine Prod.ext (diagonalPair_separates σ c hu _ _ fun z => ?_) (Prod.ext ?_ ?_)
  · simpa [extendedFramePair] using h (z,0,0)
  · simpa [extendedFramePair,diagonalPair] using h (0,0,1)
  · simpa [extendedFramePair,diagonalPair] using h (0,1,0)

include hu in
theorem planeIsometry_right (g : pairingIsometries R (extendedFramePair σ c)) (t : D) (x : V) :
    g.val (planeRight t x) = planeRight t (g.val x) := by
  apply extendedFramePair_separates σ c hu
  intro z
  obtain ⟨y,rfl⟩ := g.val.surjective z
  rw [g.property,extendedFramePair_right_right,extendedFramePair_right_right,g.property]
end Scalar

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

theorem adelicPlaneAction_levi (hu : ∀ i, IsUnit (c i)) (t : Dˣ) (g : G) (x : Z) :
    T g (adelicPlaneRight t x) = adelicPlaneRight t (T g x) := by
  have h (S : Type) [CommRing S] [Algebra ℚ S] (i : ι) : IsUnit ((1:S) ⊗ₜ[ℚ] c i) :=
    (hu i).map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] S ⊗[ℚ] D)
  exact Prod.ext (planeIsometry_right (θ.baseChange ℝ) _ (h ℝ) g.1⁻¹ (1 ⊗ₜ[ℚ] (t : D)) x.1)
    (planeIsometry_right (θ.baseChange Af) _ (h Af) g.2⁻¹ (1 ⊗ₜ[ℚ] (t : D)) x.2)

omit [Module.Finite ℚ D] in
private theorem planeTraceValue_levi (S : Type) [CommRing S] [Algebra ℚ S] (t : Dˣ)
    (u : symmetricFrequency θ) (x : planeSpaceOver ι D S) :
    planeTraceValue (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i) (1 ⊗ₜ[ℚ] (u.val : D))
      (extendedPlaneRight S t x) =
    planeTraceValue (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i)
      (1 ⊗ₜ[ℚ] ((t : D) * (u.val : D) * θ (t : D))) x := by
  change planeTraceValue _ _ _ (planeRight (1 ⊗ₜ[ℚ] (t : D)) x) = _
  have hm (p q : D) : (1 ⊗ₜ[ℚ] (p * q) : S ⊗[ℚ] D) = (1 ⊗ₜ[ℚ] p) * (1 ⊗ₜ[ℚ] q) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  rw [planeTraceValue,planeTraceValue,extendedFramePair_right_left,extendedFramePair_right_right,
    AlgebraInvolution.baseChange_tmul,hm,hm]
  simp only [← mul_assoc]
  rw [regularTrace_mul_comm S _ _ (1 ⊗ₜ[ℚ] (t : D))]
  simp only [mul_assoc]

omit [Module.Finite ℚ D] in
theorem adelicPlanePhase_levi (t : Dˣ) (u : symmetricFrequency θ) (x : Z) :
    Q u (adelicPlaneRight t x) = Q (frameLeviFrequency θ t u) x :=
  congrArg₂ splitCharacter (planeTraceValue_levi θ c ℝ t u x.1) (planeTraceValue_levi θ c Af t u x.2)

theorem planePhaseIntegralSeries_levi (t : Dˣ) (f : Z → ℂ) :
    phaseIntegralSeries μ₀ Q (f ∘ adelicPlaneRight t) = phaseIntegralSeries μ₀ Q f := by
  have he (p : Z → ℂ) : (∫ x, p (adelicPlaneRight t x) ∂planeHaar e) = ∫ x, p x ∂planeHaar e :=
    (measurePreserving_continuousPlaneRight e t).integral_comp
      (continuousPlaneRight t).toHomeomorph.measurableEmbedding p
  unfold phaseIntegralSeries
  refine congrArg₂ (· + ·) (he f) ?_
  rw [← (frameLeviFrequency θ t).tsum_eq]
  apply tsum_congr
  intro u
  rw [← he (fun x => f x * (((Q u x)⁻¹ : Circle) : ℂ))]
  simp only [Function.comp_apply,adelicPlanePhase_levi]

variable [IsSimpleRing D] [μ.IsHaarMeasure]
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i)) (hξ : IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ))

include hc hu hξ in
theorem measurePreserving_planeTheta_right (t : Dˣ) : MeasurePreserving (continuousPlaneRight t) (ξ) (ξ) := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  let : IsFiniteMeasure (η) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact planeIsometryDomain_finite_of_theta θ c hc hu μ hξ⟩
  let : MeasurableSingletonClass Z := ⟨fun x => isClosed_singleton.measurableSet⟩
  obtain ⟨p,hp⟩ := adelicPlaneRight_permutes (ι := ι) t
  have h0 : p 0 = 0 := Subtype.ext ((hp 0).symm.trans (map_zero (adelicPlaneRight t)))
  let q : Equiv.Perm {γ : Λ // γ ≠ 0} := p.subtypeEquiv fun γ => by
    rw [← h0,p.injective.ne_iff,h0]
  have hm : Measurable (continuousPlaneRight (ι := ι) t) := (continuousPlaneRight t).continuous.measurable
  refine ⟨hm,?_⟩
  ext s hs
  have he := puncturedThetaMeasure_apply (Λ) (η) (fun g => (T g).toHomeomorph.toMeasurableEquiv)
    (fun γ => (continuous_adelicPlaneAction θ c γ).measurable)
  rw [Measure.map_apply hm hs,planeThetaMeasure,he _ (hm hs),he _ hs]
  refine Eq.trans ?_ (q.tsum_eq _)
  apply tsum_congr
  intro γ
  change (η) {g | adelicPlaneRight t (T g γ.val) ∈ s} = (η) {g | T g (p γ.val) ∈ s}
  simp only [← adelicPlaneAction_levi θ c hu,hp]

include hc hu hξ in
theorem planeThetaDiscrepancy_levi (t : Dˣ) (f : Z → ℂ) :
    planeThetaDiscrepancy e θ c μ (f ∘ adelicPlaneRight t) = planeThetaDiscrepancy e θ c μ f := by
  unfold planeThetaDiscrepancy
  rw [planePhaseIntegralSeries_levi]
  exact congrArg (fun z => z - (η).real univ • phaseIntegralSeries μ₀ Q f)
    ((measurePreserving_planeTheta_right θ c μ hc hu hξ t).integral_comp
      (continuousPlaneRight t).toHomeomorph.measurableEmbedding f)

variable {r : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

variable (b : Basis (Fin r) ℚ (rationalLevels θ)) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

/-- Multiply by the pullback of a continuous function on the compact level quotient. -/
def planeLevelMultiplier (g : C(RowQuotient ℚ r, ℂ)) (f : Z → ℂ) (x : Z) : ℂ :=
  f x * g (planeLevelClass θ c b x)

local notation "M" => planeLevelMultiplier θ c b

omit [IsSimpleRing D] [Module.Finite ℚ D] in
theorem IsPlaneLevelDensity.mul {f : Z → ℂ} {p : C(RowQuotient ℚ r, ℂ)}
    (hp : IsPlaneLevelDensity e θ c b f p) (g : C(RowQuotient ℚ r, ℂ)) :
    IsPlaneLevelDensity e θ c b (M g f) (p * g) := by
  intro h
  simpa only [ContinuousMap.mul_apply,planeLevelMultiplier,mul_assoc] using hp (g * h)

include hc hu hd in
theorem planeThetaMeasure_levelClass : ∀ᵐ x ∂ξ, planeLevelClass θ c b x = matrixQuotientMap 0 := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  rw [planeThetaMeasure_eq_sum θ c hc hu hd]
  apply Measure.ae_sum_iff.mpr
  intro i
  have hm : Measurable (planeProjection θ c (planeParameter θ i)) :=
    (continuous_adelicPlaneAction θ c _).measurable
  apply (ae_map_iff hm.aemeasurable ((continuous_planeLevelClass θ c b).measurable
    (measurableSet_singleton (matrixQuotientMap 0)))).mpr
  apply Eventually.of_forall
  intro g
  obtain ⟨hr,hf⟩ := planeProjection_level θ c i g
  rw [planeLevelClass,planeLevelRow_of_level θ c b _ i hr hf]
  simpa only [add_zero,mem_singleton_iff] using matrixQuotientMap_ratRow_add ℚ r
    (rationalRow r (levelTraceCoordinates θ b i)) 0

include hd in
theorem planePhaseIntegralSeries_multiplier (g : C(RowQuotient ℚ r, ℂ)) (f : Z → ℂ)
    (hf : Integrable f μ₀) (hs : Summable (planePhaseIntegral e θ c f))
    (hi : Integrable (M g f) μ₀) (ht : Summable (planePhaseIntegral e θ c (M g f))) :
    phaseIntegralSeries μ₀ Q (M g f) = phaseIntegralSeries μ₀ Q f * g (matrixQuotientMap 0) := by
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  obtain ⟨k,hk⟩ := exists_levelApproximation (r := r)
  have hp := IsPlaneLevelDensity.mul e θ c b (isPlaneLevelDensity_of_summable e θ c b hd f hf hs) g
  rw [← planeLevelDensity_origin e θ c b hd f hf hs]
  refine tendsto_nhds_unique (tendsto_planeKernelIntegral e θ c b hd _ hi ht hk) ?_
  exact (hk.tendsto _).congr' (Eventually.of_forall fun i =>
    (planeKernelIntegral_eq_of_density e θ c b _ _ hp _ (hk.1 i).1 (hk.1 i).2.1).symm)

include hc hu hd in
theorem planeThetaDiscrepancy_multiplier [Nonempty ι] (hθ : θ.IsSecondKind)
    (g : C(RowQuotient ℚ r, ℂ)) (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d)
    (hg : planeRowTest e (M g f) ∈ schwartzBruhat ℚ d) :
    planeThetaDiscrepancy e θ c μ (M g f) = planeThetaDiscrepancy e θ c μ f * g (matrixQuotientMap 0) := by
  have h (p : Z → ℂ) (hp : planeRowTest e p ∈ schwartzBruhat ℚ d) :=
    And.intro (isPlaneRowTest_of_schwartzBruhat e p hp).2.1 (summable_planePhaseIntegral e θ c hc hu hθ hd p hp).1
  have he : (∫ x, M g f x ∂ξ) = (∫ x, f x ∂ξ) * g (matrixQuotientMap 0) := by
    rw [← integral_mul_const]
    exact integral_congr_ae ((planeThetaMeasure_levelClass θ c μ hc hu b hd).mono fun x hx =>
      congrArg (fun y => f x * g y) hx)
  rw [planeThetaDiscrepancy,he,planePhaseIntegralSeries_multiplier e θ c b hd g f
    (h _ hf).1 (h _ hf).2 (h _ hg).1 (h _ hg).2,planeThetaDiscrepancy,sub_mul,smul_mul_assoc]

end Langlands.Global.WeilSiegel
