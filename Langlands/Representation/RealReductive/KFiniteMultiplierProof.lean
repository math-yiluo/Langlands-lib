import Langlands.Representation.RealReductive.CasimirDistributionTransport
import Langlands.Representation.RealReductive.KFiniteMultiplierStatement
import Langlands.Representation.RealReductive.SphericalXiReflection
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # The Casimir multiplier laws for distributions and test functions -/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup Langlands.Shimura Function
open scoped Manifold ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace MultiplierLaws
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {R : RealReductiveGroup 𝔸 G} [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : B.IsAdaptedBasis Y s) (hΩ : R.casimir Y s ∈ R.envelopingCenter)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local notation "Ω" => R.casimir Y s
local notation "C" => R.envelopingTestAction Ω
local notation "T" => Module.End ℂ R.smoothTestFunctions
local notation "E" => R.kFiniteDistributionAlgebra
local notation "D" => R.biKFiniteTestFunctions
local notation "M" => B.casimirMultiplierDistributionAction μ
local notation "M'" => B.casimirMultiplierTestAction μ

private abbrev test (p : D) : R.smoothTestFunctions := ⟨p.val,p.2.1⟩

omit [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
private theorem exchange (a : E) : R.IsIntegralExchange μ (a : T) :=
  IsIntegralExchange.of_mem_kFiniteDistributionAlgebra a.property

section
variable (V : HilbertRepresentation.{v,0} G) [FiniteDimensional ℂ V.Space] {z : ℂ}
    (hz : UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R V.toFrechet) (R.casimir Y s) =
      algebraMap ℂ _ z) (x : V.Space) (F : V.Space →L[ℂ] ℂ)

include hY hz in
private theorem integral_distribution (α : CasimirMultiplier) (a : E) :
    (∫ g, (M α a : G → ℂ) g * F (V.action g x) ∂μ) =
      α.transform z * F (finiteDistributionAction V (a : T) x) := by
  obtain ⟨y, rfl⟩ := (R.finiteDimensionalHarishChandraEquiv V).surjective x
  exact B.integral_casimirMultiplierDistributionAction_mul_coefficient μ hY
    (isHarishChandraModuleOf_harishChandra R V.toFrechet) F y (z := z) (by rw [hz]; rfl)
    α a ((exchange μ a).isDistributionActionValue V _)

include hY hz in
private theorem integral_test (α : CasimirMultiplier) (p : D) :
    (∫ g, (M' α p : G → ℂ) g * F (V.action g x) ∂μ) =
      α.transform z * ∫ g, (p : G → ℂ) g * F (V.action g x) ∂μ := by
  obtain ⟨y, rfl⟩ := (R.finiteDimensionalHarishChandraEquiv V).surjective x
  exact B.integral_casimirMultiplierTestAction_mul_coefficient μ hY
    (isHarishChandraModuleOf_harishChandra R V.toFrechet) F y (z := z) (by rw [hz]; rfl) α p

omit [μ.Regular] in
private theorem integral_left (a : E) (p : D) :
    (∫ g, R.leftConvolution a p g * F (V.action g x) ∂μ) =
      ∫ g, (p : G → ℂ) g * (F.comp (finiteDistributionAction V (a : T))) (V.action g x) ∂μ :=
  (exchange μ a).integral_leftConvolution_coefficient V
    (R.kFiniteDistribution_commute_leftTranslateSmoothTest a) (test p) x F

omit [μ.Regular] [μ.IsInvInvariant] in
private theorem integral_right (a : E) (p : D) :
    (∫ g, R.rightConvolution p a g * F (V.action g x) ∂μ) =
      ∫ g, (p : G → ℂ) g * F (V.action g (finiteDistributionAction V (a : T) x)) ∂μ :=
  (exchange μ a).integral_rightConvolution_coefficient V
    (R.kFiniteDistribution_commute_leftTranslateSmoothTest a) (test p) x F

end

omit [MeasurableSpace G] [BorelSpace G] in
private theorem left_mem (a : E) (p : D) : R.leftConvolution a p ∈ R.smoothTestFunctions := by
  rw [← show (R.leftDistributionConvolutionTest (test p) a : G → ℂ) = R.leftConvolution a p from
    R.leftDistributionConvolutionTest_eq _ a]
  exact (R.leftDistributionConvolutionTest (test p) a).2

include hY hΩ

private theorem distribution_convolutions (α : CasimirMultiplier) (a b : E) :
    (M α (b * a) : G → ℂ) = R.leftConvolution b (M α a) ∧
    (M α (a * b) : G → ℂ) = R.rightConvolution (M α a) b := by
  constructor
  · have h := left_mem b (M α a)
    apply eq_of_casimirCoefficient μ hY hΩ (M α (b*a)).2.1.1.continuous (M α (b*a)).2.1.2
      h.1.continuous h.2
    intro V _ χ hz x F
    rw [integral_left μ V x F, integral_distribution μ hY V hz, integral_distribution μ hY V hz]
    exact congrArg (fun y => α.transform (χ ⟨Ω,hΩ⟩) * F y)
      ((exchange μ b).finiteDistributionAction_mul V (exchange μ a)
        (R.kFiniteDistribution_commute_leftTranslateSmoothTest a) x)
  · have h := (exchange μ b).rightConvolution_mem (test (M α a))
    apply eq_of_casimirCoefficient μ hY hΩ (M α (a*b)).2.1.1.continuous (M α (a*b)).2.1.2
      h.1.continuous h.2
    intro V _ χ hz x F
    rw [integral_right μ V x F, integral_distribution μ hY V hz, integral_distribution μ hY V hz]
    exact congrArg (fun y => α.transform (χ ⟨Ω,hΩ⟩) * F y)
      ((exchange μ a).finiteDistributionAction_mul V (exchange μ b)
        (R.kFiniteDistribution_commute_leftTranslateSmoothTest b) x)

private theorem test_convolutions (α : CasimirMultiplier) (b : E) (p q : D) :
    ((q : G → ℂ) = R.leftConvolution b p → (M' α q : G → ℂ) = R.leftConvolution b (M' α p)) ∧
    ((q : G → ℂ) = R.rightConvolution p b → (M' α q : G → ℂ) = R.rightConvolution (M' α p) b) := by
  constructor
  · intro hq
    have h := left_mem b (M' α p)
    apply eq_of_casimirCoefficient μ hY hΩ (M' α q).2.1.1.continuous (M' α q).2.1.2 h.1.continuous h.2
    intro V _ χ hz x F
    rw [integral_left μ V x F, integral_test μ hY V hz, integral_test μ hY V hz, hq,
      integral_left μ V x F]
  · intro hq
    have h := (exchange μ b).rightConvolution_mem (test (M' α p))
    apply eq_of_casimirCoefficient μ hY hΩ (M' α q).2.1.1.continuous (M' α q).2.1.2 h.1.continuous h.2
    intro V _ χ hz x F
    rw [integral_right μ V x F, integral_test μ hY V hz, integral_test μ hY V hz, hq,
      integral_right μ V x F]

section Transport

variable (σ : R.SmoothKAutomorphism) (hσ : Involutive σ.toMulEquiv)
    (hc : σ.transport (R.envelopingTestAction (R.casimir Y s)) = R.envelopingTestAction (R.casimir Y s))

include hσ hc

private theorem transport_distribution (α : CasimirMultiplier) (a : E) :
    (M α (σ.distributionTransport a) : G → ℂ) = (M α a : G → ℂ) ∘ σ.toMulEquiv.symm := by
  have h : (M α a : G → ℂ) ∘ σ.toMulEquiv.symm ∈ R.smoothTestFunctions :=
    (σ.pullback.symm (test (M α a))).2
  apply eq_of_casimirCoefficient μ hY hΩ (M α (σ.distributionTransport a)).2.1.1.continuous
    (M α (σ.distributionTransport a)).2.1.2 h.1.continuous h.2
  intro V _ χ hz x F
  have hw := σ.scalar_pullRepresentation V μ hc hz
  rw [integral_distribution μ hY V hz, σ.integral_comp_symm_mul μ hσ _ (fun g => F (V.action g x))]
  refine Eq.trans ?_ (integral_distribution μ hY (σ.pullRepresentation V) hw x F α a).symm
  exact congrArg (fun y => α.transform (χ ⟨Ω,hΩ⟩) * F y)
    ((exchange μ a).finiteDistributionAction_transport σ V μ x)

private theorem transport_test (α : CasimirMultiplier) (p q : D)
    (hq : (q : G → ℂ) = (p : G → ℂ) ∘ σ.toMulEquiv.symm) :
    (M' α q : G → ℂ) = (M' α p : G → ℂ) ∘ σ.toMulEquiv.symm := by
  have h : (M' α p : G → ℂ) ∘ σ.toMulEquiv.symm ∈ R.smoothTestFunctions :=
    (σ.pullback.symm (test (M' α p))).2
  apply eq_of_casimirCoefficient μ hY hΩ (M' α q).2.1.1.continuous (M' α q).2.1.2 h.1.continuous h.2
  intro V _ χ hz x F
  have hw := σ.scalar_pullRepresentation V μ hc hz
  rw [integral_test μ hY V hz, hq, σ.integral_comp_symm_mul μ hσ _ (fun g => F (V.action g x)),
    σ.integral_comp_symm_mul μ hσ _ (fun g => F (V.action g x))]
  exact (integral_test μ hY (σ.pullRepresentation V) hw x F α p).symm

end Transport

omit [μ.Regular] in
private theorem casimir_shift (p q : D) (w : ℂ)
    (he : ∀ (V : HilbertRepresentation.{v,0} G) [FiniteDimensional ℂ V.Space]
      (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
      UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R V.toFrechet) Ω =
        algebraMap ℂ _ (χ ⟨Ω,hΩ⟩) →
      ∀ (x : V.Space) (F : V.Space →L[ℂ] ℂ), (∫ g, (q : G → ℂ) g * F (V.action g x) ∂μ) =
        (χ ⟨Ω,hΩ⟩ - w) * ∫ g, (p : G → ℂ) g * F (V.action g x) ∂μ) :
    (q : G → ℂ) = R.leftConvolution C p - w • (p : G → ℂ) := by
  have hL := R.envelopingTestAction_commute_leftTranslateSmoothTest Ω
  have h : R.leftConvolution C p ∈ R.smoothTestFunctions := by
    change R.leftConvolution C (test p) ∈ _
    rw [IsIntegralExchange.leftConvolution_eq_invert hL]
    exact (R.invertSmoothTest (C (R.invertSmoothTest (test p)))).2
  have hs := R.smoothTestFunctions.smul_mem w p.2.1
  have hr := R.smoothTestFunctions.sub_mem h hs
  apply eq_of_casimirCoefficient μ hY hΩ q.2.1.1.continuous q.2.1.2 hr.1.continuous hr.2
  intro V _ χ hz x F
  let z := χ ⟨Ω,hΩ⟩
  have hi {f : G → ℂ} (hf : f ∈ R.smoothTestFunctions) :
      Integrable (fun g => f g * F (V.action g x)) μ :=
    (hf.1.continuous.mul (F.continuous.comp (V.continuous_action.comp
      (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport hf.2.mul_right
  have hc := (IsIntegralExchange.envelopingTestAction (R := R) (μ := μ) Ω).integral_leftConvolution_coefficient
    V hL (test p) x F
  change (∫ g, R.leftConvolution C p g * F (V.action g x) ∂μ) =
    ∫ g, (p : G → ℂ) g * F (finiteDistributionAction V C (V.action g x)) ∂μ at hc
  have hscalar := (finiteDistributionAction_scalar_iff V μ z).mp hz
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (hi h) (hi hs), he V χ hz x F, hc, sub_mul]
  simp only [hscalar, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  simp_rw [mul_comm _ z, mul_assoc, integral_const_mul]
  rfl

private theorem shifts (α α' : CasimirMultiplier) (w : ℂ)
    (h : ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      α'.transform (χ ⟨Ω,hΩ⟩) = (χ ⟨Ω,hΩ⟩ - w) * α.transform (χ ⟨Ω,hΩ⟩)) :
    (∀ a : E, (M α' a : G → ℂ) = R.leftConvolution C (M α a) - w • (M α a : G → ℂ)) ∧
    (∀ p : D, (M' α' p : G → ℂ) = R.leftConvolution C (M' α p) - w • (M' α p : G → ℂ)) := by
  constructor
  · intro a
    apply casimir_shift μ hY hΩ
    intro V _ χ hz x F
    rw [integral_distribution μ hY V hz, integral_distribution μ hY V hz, h, mul_assoc]
  · intro p
    apply casimir_shift μ hY hΩ
    intro V _ χ hz x F
    rw [integral_test μ hY V hz, integral_test μ hY V hz, h, mul_assoc]

end MultiplierLaws

open MultiplierLaws

/-- The shifted wave construction satisfies the simultaneous Casimir multiplier laws. -/
theorem kFiniteMultiplier (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    KFiniteMultiplierStatement.{u,v,w} R := by
  intro σ hσ D hD B hBD N Y s hB hΩ ν hν
  have hinv : Involutive σ.toMulEquiv := by
    rcases hσ with h | ⟨ι, -, h⟩
    · rw [h]; exact fun _ => rfl
    · intro g
      apply R.toUnits_injective
      simp only [h, AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]
  have hc := hB.transport_casimir σ D hD hBD
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let := R.t2Space
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ := measureFromTop ν
  let : μ.IsHaarMeasure := isHaarMeasure_measureFromTop ν
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_haar μ
  let : μ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μ
  refine ⟨B.casimirMultiplierDistributionAction μ, B.casimirMultiplierTestAction μ, ?_,
    distribution_convolutions μ hB hΩ, test_convolutions μ hB hΩ,
    transport_distribution μ hB hΩ σ hinv hc, transport_test μ hB hΩ σ hinv hc,
    shifts μ hB hΩ, B.tsupport_casimirMultiplierDistributionAction_subset μ, ?_⟩
  · intro V _ ρ dπ hHC χ hχ p
    constructor
    · intro a T hT x y hy
      exact B.integrated_casimirMultiplierDistributionAction_of_character ν hB hΩ hHC hχ p a hT x y hy
    · intro f T T' hT hT' x
      exact B.integrated_casimirMultiplierTestAction_of_character ν hB hΩ hHC hχ p f hT hT' x
  · intro w₀
    obtain ⟨α, hr, hn, hα⟩ := CasimirMultiplier.exists_normalized_shrinkingProfiles w₀
    refine ⟨α, hr, fun j χ hχ => by rw [hχ]; exact hn j, ?_⟩
    intro h hh a ha β hβ
    have ht := B.tendsto_integral_casimirMultiplierDistributionAction_mul μ α hr hα hh.1 a ha hβ
    simp only [μ, integral_measureFromTop] at ht
    exact ht

end Langlands.RealReductive
