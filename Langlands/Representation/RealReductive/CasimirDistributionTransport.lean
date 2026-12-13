import Langlands.Representation.RealReductive.FiniteDistributionAction
import Langlands.Representation.RealReductive.KFiniteDensityOperatorCalculus
import Langlands.Analysis.Local.InvolutiveHaarCharacter

/-! # Transport of the finite-dimensional distribution action and the Casimir -/
noncomputable section

open Filter Function Langlands.LinearLieGroup Langlands.Archimedean Set MeasureTheory
open scoped ContDiff Manifold Topology Pointwise

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local notation "D₀" => R.smoothTestFunctions
local notation "T" => Module.End ℂ D₀
local notation "K" => (R.maximalCompact : Set G)

variable {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (σ : R.SmoothKAutomorphism) (V : HilbertRepresentation.{v,w} G)

local notation "Ω" => R.casimir Y s
local notation "C" => R.envelopingTestAction Ω

/-- The representation on the same Hilbert space with action pulled back by `σ`. -/
def SmoothKAutomorphism.pullRepresentation : HilbertRepresentation.{v,w} G where
  Space := V.Space
  action := V.action.comp σ.toMulEquiv.toMonoidHom
  continuous_action := V.continuous_action.comp
    ((σ.toHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd)

local notation "W" => σ.pullRepresentation V

instance [FiniteDimensional ℂ V.Space] : FiniteDimensional ℂ (W).Space :=
  inferInstanceAs (FiniteDimensional ℂ V.Space)

theorem CasimirForm.IsAdaptedBasis.transport_casimir (hY : B.IsAdaptedBasis Y s)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (hB : ∀ X Z, B.form (D X) (D Z) = B.form X Z) : σ.transport C = C := by
  have hi : Injective D := by
    intro x y he
    rw [← Langlands.CasimirTensor.sum_smul_form_smul hY.1 hY.2 x,
      ← Langlands.CasimirTensor.sum_smul_form_smul hY.1 hY.2 y]
    exact Finset.sum_congr rfl fun i _ => by rw [← hB x, ← hB y, he]
  let e := LinearEquiv.ofInjectiveEndo D hi
  let Q := (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)).toLinearMap
  let Φ := ((LinearMap.mul ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)).comp Q).compl₂ Q
  have he := congrArg R.envelopingTestAction
    (hY.sum_smul_bilin_map D e.symm.toLinearMap e.apply_symm_apply hB Φ)
  simp only [casimir, map_sum, map_smul, map_mul, R.transport_envelopingTestAction_ι_tmul σ D hD]
  have hmul (a b : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
      LinearMap.mul ℂ _ a b = a * b := rfl
  simp only [Φ, Q, LinearMap.compl₂_apply, LinearMap.comp_apply, hmul,
    map_sum, map_smul, map_mul] at he
  exact he

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

theorem SmoothKAutomorphism.integral_comp_symm_mul (hσ : Involutive σ.toMulEquiv)
    (p f : G → ℂ) : (∫ g, (p ∘ σ.toMulEquiv.symm) g * f g ∂μ) =
      ∫ g, p g * f (σ.toMulEquiv g) ∂μ := by
  have := R.locallyCompactSpace
  let e : G ≃ₜ* G := ⟨σ.toMulEquiv, σ.toHomeomorph.continuous, σ.toHomeomorph.symm.continuous⟩
  have he : MeasurePreserving e μ μ := by
    refine ⟨e.continuous.measurable, ?_⟩
    have hc := Langlands.RankinSelberg.TwoBlockFirstBlockLaurent.mulEquivHaarChar_eq_one_of_involutive e hσ
    simpa only [hc, one_smul] using mulEquivHaarChar_smul_map μ e
  rw [← he.integral_comp e.toHomeomorph.measurableEmbedding (fun g => (p ∘ σ.toMulEquiv.symm) g * f g)]
  exact integral_congr_ae (Eventually.of_forall fun g =>
    congrArg (fun y => p y * f (σ.toMulEquiv g)) (σ.toMulEquiv.symm_apply_apply g))

variable [FiniteDimensional ℂ V.Space]
local notation "P" => finiteDistributionAction V
local notation "H" => harishChandraSpace R V.toFrechet
local notation "L" => UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R V.toFrechet) Ω

open private smooth_finite_coefficient from Langlands.Representation.RealReductive.FiniteDistributionAction

omit [μ.Regular] in
theorem IsIntegralExchange.finiteDistributionAction_transport {a : T} (ha : R.IsIntegralExchange μ a)
    (x : V.Space) : P (σ.transport a) x = finiteDistributionAction W a x := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun F => ?_
  obtain ⟨q, U, ho, hK, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact R.isCompact_maximalCompact
    (smooth_finite_coefficient (R := R) V x F)
  have h := (ha.transport σ).isDistributionActionValue V x F q q.2
    (mem_nhdsSet_iff_exists.mpr ⟨U, ho, hK, fun _ hg => hq hg⟩)
  have h' := ha.isDistributionActionValue W x F (σ.pullback q) (σ.pullback q).2
    (mem_nhdsSet_iff_exists.mpr ⟨σ.toMulEquiv ⁻¹' U, ho.preimage σ.toHomeomorph.continuous,
      fun g hg => hK (show σ.toMulEquiv g ∈ R.maximalCompact by
        rw [← σ.map_maximalCompact]; exact ⟨g, hg, rfl⟩), fun _ hg => hq hg⟩)
  refine h.trans (Eq.trans ?_ h'.symm)
  rw [distributionPairing, distributionPairing, dite_eq_left q.2,
    dite_eq_left (σ.pullback q).2, σ.transport_apply_apply, map_one]

include μ in
omit [μ.Regular] in
theorem finiteDistributionAction_casimir (x : H) :
    P C (R.finiteDimensionalHarishChandraEquiv V x) = R.finiteDimensionalHarishChandraEquiv V (L x) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun F => ?_
  obtain ⟨q, U, ho, hK, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact R.isCompact_maximalCompact
    (smooth_finite_coefficient (R := R) V (R.finiteDimensionalHarishChandraEquiv V x) F)
  have ha := IsIntegralExchange.envelopingTestAction (R := R) (μ := μ) Ω
  have h := ha.isDistributionActionValue V _ F q q.2
    (mem_nhdsSet_iff_exists.mpr ⟨U, ho, hK, fun _ hg => hq hg⟩)
  rw [h, distributionPairing, dite_eq_left q.2]
  have he := envelopingTestAction_casimir_eqOn_coefficient
    (isHarishChandraModuleOf_harishChandra R V.toFrechet) F (ContinuousLinearMap.id ℝ ℂ)
    Y s x q ho hq (hK R.maximalCompact.one_mem)
  rw [he]
  dsimp only [ContinuousLinearMap.id_apply]
  rw [map_one]
  rfl

include μ in
omit [μ.Regular] in
theorem finiteDistributionAction_scalar_iff (z : ℂ) :
    L = algebraMap ℂ _ z ↔ ∀ x : V.Space, P C x = z • x := by
  let e := R.finiteDimensionalHarishChandraEquiv V
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [finiteDistributionAction_casimir V μ, h, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul]
  · intro h
    apply LinearMap.ext
    intro x
    apply e.injective
    rw [← finiteDistributionAction_casimir V μ, h, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul]

include μ in
omit [μ.Regular] in
theorem SmoothKAutomorphism.scalar_pullRepresentation (h : σ.transport C = C)
    {z : ℂ} (hz : L = algebraMap ℂ _ z) :
    UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R (W).toFrechet) Ω =
      algebraMap ℂ _ z := by
  apply (finiteDistributionAction_scalar_iff W μ z).mpr
  intro x
  have ha := IsIntegralExchange.envelopingTestAction (R := R) (μ := μ) Ω
  refine (ha.finiteDistributionAction_transport σ V μ x).symm.trans ?_
  rw [h]
  exact (finiteDistributionAction_scalar_iff V μ z).mp hz x

end Langlands.RealReductive.RealReductiveGroup
