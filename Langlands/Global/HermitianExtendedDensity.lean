import Langlands.Global.HermitianPlaneSummability
import Langlands.Global.HermitianPlaneVolume
import Langlands.Global.HermitianLevelApproximation

/-! # Continuous densities of Hermitian levels for the extended space -/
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
open Filter _root_.Topology
variable {r : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

local notation "ρ" => rectangleMeasure ℚ 1 r
local notation "ν" => matrixQuotientHaar ℚ 1 r
local notation "χ" => quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r
variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : Basis (Fin r) ℚ (rationalLevels θ))
local notation "μ₀" => planeHaar e
local notation "Q" => adelicPlanePhase θ c
local notation "T" => phaseFourier μ₀ (adelicPlanePairing θ c)

/-- Adelic trace coordinates of the value of the extended Hermitian form. -/
def planeLevelRow (x : Z) : RowVector ℚ r :=
  joinRow r (traceLevelTuple θ b ℝ (planeValueOver θ c ℝ x.1),
    traceLevelTuple θ b Af (planeValueOver θ c Af x.2))

omit [Module.Finite ℚ D] in
theorem planeLevelRow_character (x : Z) (t : symmetricFrequency θ) :
    pairingCharacter ℚ (standardCharacter ℚ) r (levelFrequencyRow θ b (frequencyLevel θ t))
      (planeLevelRow θ c b x) = (Q t x : ℂ) := by
  let u := planeValueOver θ c ℝ x.1
  let v := planeValueOver θ c Af x.2
  let y := frequencyLevel θ t
  change standardCharacter ℚ (∑ i, joinAdele (traceLevelTuple θ b ℝ u i, traceLevelTuple θ b Af v i) *
    algebraMap ℚ (Adeles ℚ) (b.equivFun y i)) = _
  rw [← joinAdele_dot,← traceLevelTuple_dot,← traceLevelTuple_dot,joinAdele_character]
  rfl

theorem planeLevelRow_of_level [IsSimpleRing D] (x : Z) (t : rationalLevels θ)
    (hr : planeValueOver θ c ℝ x.1 = realLevel θ t)
    (hf : planeValueOver θ c Af x.2 = finiteLevel θ t) :
    planeLevelRow θ c b x = ratRow ℚ r (rationalRow r (levelTraceCoordinates θ b t)) := by
  rw [planeLevelRow,hr,hf,realLevel,finiteLevel]
  ext i j
  change joinAdele (traceLevelTuple θ b ℝ (1 ⊗ₜ[ℚ] (t : D)) j,
    traceLevelTuple θ b Af (1 ⊗ₜ[ℚ] (t : D)) j) =
    algebraMap ℚ (Adeles ℚ) (levelTraceCoordinates θ b t j)
  rw [traceLevelTuple_rational,traceLevelTuple_rational,joinAdele_rational]

theorem continuous_planeLevelRow : Continuous (planeLevelRow θ c b) := by
  have h₁ : Continuous (traceLevelTuple θ b ℝ) := by
    refine continuous_pi fun i => ?_
    exact (IsModuleTopology.continuous_of_linearMap (Langlands.Algebra.regularTrace ℝ A)).comp
      (continuous_const.mul continuous_id)
  have h₂ : Continuous (traceLevelTuple θ b Af) := by
    refine continuous_pi fun i => ?_
    exact (IsModuleTopology.continuous_of_linearMap (Langlands.Algebra.regularTrace Af F)).comp
      (continuous_const.mul continuous_id)
  exact (joinRow r).continuous.comp ((h₁.comp (continuous_planeValueOver θ c ℝ)).prodMap
    (h₂.comp (continuous_planeValueOver θ c Af)))

/-- Class of a Hermitian value modulo rational symmetric levels. -/
def planeLevelClass (x : Z) : RowQuotient ℚ r := matrixQuotientMap (planeLevelRow θ c b x)

theorem continuous_planeLevelClass : Continuous (planeLevelClass θ c b) :=
  (continuous_matrixQuotientMap ℚ r).comp (continuous_planeLevelRow θ c b)

/-- The functional obtained by pushing an integrable weight to the compact level quotient. -/
def planeLevelFunctional (f : Z → ℂ) (hf : Integrable f μ₀) : C(RowQuotient ℚ r, ℂ) →L[ℂ] ℂ :=
  weightedImageFunctional μ₀ (planeLevelClass θ c b) (continuous_planeLevelClass θ c b).measurable f hf

/-- Fourier expansion of the weighted level functional. -/
def planeLevelDensity (f : Z → ℂ) (hf : Integrable f μ₀) : C(RowQuotient ℚ r, ℂ) :=
  characterDensity χ (planeLevelFunctional e θ c b f hf)

/-- Integral identity specifying a continuous density on the level quotient. -/
def IsPlaneLevelDensity (f : Z → ℂ) (p : C(RowQuotient ℚ r, ℂ)) : Prop :=
  ∀ g : C(RowQuotient ℚ r, ℂ), (∫ y, p y * g y ∂ν) = ∫ x, f x * g (planeLevelClass θ c b x) ∂planeHaar e

theorem planeLevelFunctional_frequency (f : Z → ℂ) (hf : Integrable f μ₀) (t : symmetricFrequency θ) :
    planeLevelFunctional e θ c b f hf (star (χ (levelFrequencyRow θ b (frequencyLevel θ t)))) =
      planePhaseIntegral e θ c f t := by
  let C₀ := levelFrequencyRow θ b (frequencyLevel θ t)
  change (∫ x, f x * star (χ C₀ (planeLevelClass θ c b x)) ∂planeHaar e) = _
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [planeLevelClass,quotientCharacter_mk,C₀,planeLevelRow_character,Circle.coe_inv_eq_conj]
  rfl

variable [Nontrivial D] (hd : ∀ u : D, u ≠ 0 → IsUnit u)
include hd in
theorem summable_planeLevelFunctional (f : Z → ℂ) (hf : Integrable f μ₀)
    (hs : Summable (planePhaseIntegral e θ c f)) :
    Summable fun i => ‖planeLevelFunctional e θ c b f hf (star (χ i))‖ := by
  let L := planeLevelFunctional e θ c b f hf
  refine Summable.add_compl (s := {0}) (hasSum_singleton 0 (fun i => ‖L (star (χ i))‖)).summable ?_
  apply (nonzeroFrequencyEquiv θ b (fun t ht => hd _ (fun h => ht (Subtype.ext h)))).summable_iff.mp
  exact hs.norm.congr fun t => congrArg norm (planeLevelFunctional_frequency e θ c b f hf t).symm

include hd in
theorem isPlaneLevelDensity_of_summable (f : Z → ℂ) (hf : Integrable f μ₀)
    (hs : Summable (planePhaseIntegral e θ c f)) :
    IsPlaneLevelDensity e θ c b f (planeLevelDensity e θ c b f hf) := by
  have := matrixQuotientHaar_isAddHaarMeasure ℚ 1 r
  intro g
  exact integral_characterDensity χ
    (isCharacterFamily_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (planeLevelFunctional e θ c b f hf) ν
    (integral_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (quotientCharacter_separates ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (summable_planeLevelFunctional e θ c b hd f hf hs) g

include hd in
theorem planeLevelDensity_origin (f : Z → ℂ) (hf : Integrable f μ₀)
    (hs : Summable (planePhaseIntegral e θ c f)) :
    planeLevelDensity e θ c b f hf (matrixQuotientMap 0) = phaseIntegralSeries μ₀ Q f := by
  let L := planeLevelFunctional e θ c b f hf
  let ev : C(RowQuotient ℚ r, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (matrixQuotientMap 0)
  have h := isCharacterFamily_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r
  have hzero : L (star (χ 0)) = ∫ x, f x ∂planeHaar e := by
    rw [h.zero,star_one]
    change (∫ x, f x * (1 : ℂ) ∂planeHaar e) = _
    simp
  have h0 (i : RatRow ℚ r) : ev (χ i) = 1 := by
    change χ i (matrixQuotientMap 0) = 1
    rw [quotientCharacter_mk]
    simp [pairingCharacter]
  change ev (characterDensity χ L) = _
  rw [characterDensity,ev.map_tsum (summable_characterDensity χ h L
    (summable_planeLevelFunctional e θ c b hd f hf hs)),phaseIntegralSeries,← hzero]
  simp only [map_smul,h0,smul_eq_mul,mul_one]
  apply HasSum.tsum_eq
  refine HasSum.add_compl (s := {0}) (hasSum_singleton 0 (fun i => L (star (χ i)))) ?_
  apply (nonzeroFrequencyEquiv θ b (fun t ht => hd _ (fun h => ht (Subtype.ext h)))).hasSum_iff.mp
  exact hs.hasSum.congr_fun (fun t => planeLevelFunctional_frequency e θ c b f hf t)

/-- Integral of the test against a periodized kernel of the Hermitian value. -/
def planeKernelIntegral (f : Z → ℂ) (k : RowVector ℚ r → ℂ) : ℂ :=
  ∫ x, f x * periodization ℚ r k (planeLevelRow θ c b x) ∂planeHaar e

omit [Nontrivial D] [Module.Finite ℚ D] in
theorem planeKernelIntegral_eq_of_density (f : Z → ℂ) (p : C(RowQuotient ℚ r, ℂ))
    (hp : IsPlaneLevelDensity e θ c b f p) (k : RowVector ℚ r → ℂ)
    (hc : Continuous k) (hk : HasCompactSupport k) :
    planeKernelIntegral e θ c b f k = ∫ v, p (matrixQuotientMap v) * k v ∂ρ := by
  rw [← integral_weighted_periodization p k hc hk,hp]
  unfold planeKernelIntegral planeLevelClass
  simp_rw [quotientPeriodization_mk]

variable {J : Type*} {l : Filter J} {k : J → RowVector ℚ r → ℂ}
include hd in
theorem tendsto_planeKernelIntegral (f : Z → ℂ) (hf : Integrable f μ₀)
    (hs : Summable (planePhaseIntegral e θ c f)) (hk : IsLevelApproximation l k) :
    Tendsto (fun i => planeKernelIntegral e θ c b f (k i)) l (𝓝 (phaseIntegralSeries μ₀ Q f)) := by
  rw [← planeLevelDensity_origin e θ c b hd f hf hs]
  exact (hk.tendsto _).congr' (Eventually.of_forall fun i =>
    (planeKernelIntegral_eq_of_density e θ c b f _ (isPlaneLevelDensity_of_summable e θ c b hd f hf hs)
      _ (hk.1 i).1 (hk.1 i).2.1).symm)

omit [Nontrivial D] in
include hd in
/-- Simultaneous approximation for a row Schwartz–Bruhat test and its transform. -/
theorem tendsto_planeKernelIntegral_fourier [IsSimpleRing D] [Nonempty ι]
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i)) (hθ : θ.IsSecondKind)
    (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) (hk : IsLevelApproximation l k) :
    Tendsto (fun i => planeKernelIntegral e θ c b f (k i)) l (𝓝 (phaseIntegralSeries μ₀ Q f)) ∧
    Tendsto (fun i => planeKernelIntegral e θ c b (T f) (k i)) l (𝓝 (phaseIntegralSeries μ₀ Q (T f))) := by
  obtain ⟨hs,ht⟩ := summable_planePhaseIntegral e θ c hc hu hθ hd f hf
  exact ⟨tendsto_planeKernelIntegral e θ c b hd f (isPlaneRowTest_of_schwartzBruhat e f hf).2.1 hs hk,
    tendsto_planeKernelIntegral e θ c b hd _ (planeFourier_properties e θ c hc hu f hf).1 ht hk⟩

end Langlands.Global.WeilSiegel
