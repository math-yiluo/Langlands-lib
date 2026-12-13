import Langlands.Representation.RealReductive.CompactDistributionSpectrum
import Langlands.Representation.RealReductive.CartanWaveCompactOrbit
import Langlands.Representation.RealReductive.CasimirMultiplierTestRepresentation

/-! # The Casimir multiplier on K-finite distributions -/

noncomputable section

open Filter Function Langlands.LinearLieGroup MeasureTheory Set
open scoped DirectSum Topology

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "D₀" => R.smoothTestFunctions
local notation "T" => Module.End ℂ R.smoothTestFunctions
local notation "E" => R.kFiniteDistributionAlgebra
local notation "C" => B.compactCasimirTestAction
local notation "W" => B.compactDistributionEigenspace μ

private local instance : AddCommGroup T := inferInstance
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

/-- The multiplier applies the shifted wave convolution separately to each
right compact Casimir component of a distribution and sums the resulting tests. -/
def casimirMultiplierDistributionAction (α : CasimirMultiplier) :
    E →ₗ[ℂ] R.biKFiniteTestFunctions :=
  (DirectSum.toModule ℂ ℝ R.biKFiniteTestFunctions fun lam =>
    (B.shiftedWaveConvolution μ lam α).comp (W lam).subtype).comp
    (B.compactDistributionSumEquiv μ).symm.toLinearMap

local notation "M" => B.casimirMultiplierDistributionAction μ

omit [μ.IsInvInvariant] in
include B μ in
theorem compactDistribution_induction {P : E → Prop} (a : E)
    (he : ∀ (lam : ℝ) (b : E), (b : T) * C = (lam : ℂ) • (b : T) → P b)
    (hadd : ∀ b c, P b → P c → P (b + c)) : P a := by
  have ha : a ∈ ⨆ lam, W lam := by rw [B.iSup_compactDistributionEigenspace_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction W (motive := P) ha (fun lam b hb => he lam b ?_) ?_ hadd
  · exact (B.mem_compactDistributionEigenspace μ).mp hb
  · exact he 0 0 (by change (0 : T) * C = _ • (0 : T); rw [zero_mul, smul_zero])

theorem casimirMultiplierDistributionAction_of_eigen (α : CasimirMultiplier) (a : E) {lam : ℝ}
    (ha : (a : T) * C = (lam : ℂ) • (a : T)) :
    M α a = B.shiftedWaveConvolution μ lam α a := by
  let b : W lam := ⟨a, (B.mem_compactDistributionEigenspace μ).mpr ha⟩
  have he := (B.compactDistributionSumEquiv μ).symm_apply_eq.mpr
    (B.compactDistributionSumEquiv_lof μ lam b).symm
  rw [casimirMultiplierDistributionAction, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change (B.compactDistributionSumEquiv μ).symm a = _ at he
  rw [he, DirectSum.toModule_lof]
  rfl

theorem tsupport_casimirMultiplierDistributionAction_subset (α : CasimirMultiplier) (a : E) :
    tsupport (M α a : G → ℂ) ⊆ R.cartanTube B α.radius := by
  induction a using B.compactDistribution_induction μ with
  | he lam b hb =>
    rw [B.casimirMultiplierDistributionAction_of_eigen μ α b hb]
    exact B.tsupport_shiftedWaveConvolution_subset μ lam α b
  | hadd b c hb hc =>
    rw [map_add, Submodule.coe_add]
    exact (tsupport_add _ _).trans (union_subset hb hc)

variable {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}

theorem integral_casimirMultiplierDistributionAction_mul_of_local_casimir (hY : B.IsAdaptedBasis Y s)
    (α : CasimirMultiplier) (a : E) (q : D₀) (z : ℂ)
    (hq : EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
      ((z • q : D₀) : G → ℂ) (R.cartanTube B (1 + (α.radius + 1)))) :
    (∫ g, (M α a : G → ℂ) g * (q : G → ℂ) g ∂μ) = α.transform z * ((a : T) q : G → ℂ) 1 := by
  induction a using B.compactDistribution_induction μ with
  | he lam b hb =>
    rw [B.casimirMultiplierDistributionAction_of_eigen μ α b hb]
    exact B.integral_shiftedWaveConvolution_mul μ hY α b hb q z hq
  | hadd b c hb hc =>
    have hi (p : R.biKFiniteTestFunctions) : Integrable
        (fun g => (p : G → ℂ) g * (q : G → ℂ) g) μ :=
      (p.2.1.1.continuous.mul q.2.1.continuous).integrable_of_hasCompactSupport
        (p.2.1.2.mul_right)
    rw [map_add, Submodule.coe_add]
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (hi _) (hi _), hb, hc, ← mul_add]
    rfl

theorem integral_casimirMultiplierDistributionAction_mul_coefficient (hY : B.IsAdaptedBasis Y s)
    {π : FrechetRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hHC : IsHarishChandraModuleOf R π ρ dπ) (F : π.Space →L[ℂ] ℂ)
    (x : harishChandraSpace R π) {z : ℂ}
    (hz : UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x = z • x)
    (α : CasimirMultiplier) (a : E) {y : π.Space}
    (hy : R.IsDistributionActionValue π.action a x y) :
    (∫ g, (M α a : G → ℂ) g * F (π.action g x) ∂μ) = α.transform z * F y := by
  let t := 1 + (α.radius + 1)
  obtain ⟨q, U, ho, hU, hq, he⟩ := exists_smoothTest_casimir_coefficient hHC F
    (ContinuousLinearMap.id ℝ ℂ) Y s x (z' := z) hz (fun _ => rfl) (B.isCompact_cartanTube t)
  have hK : (R.maximalCompact : Set G) ⊆ R.cartanTube B t := fun k hk =>
    ⟨k, hk, 0, R.pSpace.zero_mem, by rw [map_zero]; exact sq_nonneg _, by simp⟩
  have hF : F y = ((a : T) q : G → ℂ) 1 := by
    have h := hy F q q.2 (mem_nhdsSet_iff_exists.mpr ⟨U, ho, hK.trans hU, fun _ hg => hq hg⟩)
    rw [distributionPairing, dite_eq_left q.2] at h
    exact h
  rw [hF, ← B.integral_casimirMultiplierDistributionAction_mul_of_local_casimir μ hY α a q z
    (he.mono hU)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  by_cases hg : (M α a : G → ℂ) g = 0
  · simp [hg]
  have ht := B.cartanTube_mono α.radius_nonneg (show α.radius ≤ t by unfold t; linarith)
  exact congrArg ((M α a : G → ℂ) g * ·) (hq (hU (ht
    (B.tsupport_casimirMultiplierDistributionAction_subset μ α a (subset_tsupport _ hg))))).symm

variable [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (ν : Measure (⊤ : Subgroup G)) [Measure.IsHaarMeasure (measureFromTop ν)]
    [Measure.Regular (measureFromTop ν)] [Measure.IsMulRightInvariant (measureFromTop ν)]
    [Measure.IsInvInvariant (measureFromTop ν)]

/-- The representation identity holds vectorwise under the single Casimir equation. -/
theorem integrated_casimirMultiplierDistributionAction (hY : B.IsAdaptedBasis Y s)
    {V : HilbertRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)}
    (hHC : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
    (x : harishChandraSpace R V.toFrechet) {z : ℂ}
    (hz : UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x = z • x)
    (α : CasimirMultiplier) (a : E) {S : V.Space →L[ℂ] V.Space}
    (hS : HasIntegratedOperator V.action ⊤ ν
      (B.casimirMultiplierDistributionAction (measureFromTop ν) α a) S)
    {y : V.Space} (hy : R.IsDistributionActionValue V.action a (x : V.toFrechet.Space) y) :
    S (x : V.toFrechet.Space) = α.transform z • y := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun F => ?_
  rw [map_smul, smul_eq_mul]
  refine (dual_integratedOperator_eq_integral ν hS (x : V.toFrechet.Space) F).trans ?_
  exact B.integral_casimirMultiplierDistributionAction_mul_coefficient (measureFromTop ν)
    hY hHC F x hz α a hy

theorem integrated_casimirMultiplierDistributionAction_of_character (hY : B.IsAdaptedBasis Y s)
    (hΩ : R.casimir Y s ∈ R.envelopingCenter)
    {V : HilbertRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)}
    (hHC : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ} (hχ : HasSpecifiedInfinitesimalCharacter R dπ χ)
    (α : CasimirMultiplier) (a : E) {S : V.Space →L[ℂ] V.Space}
    (hS : HasIntegratedOperator V.action ⊤ ν
      (B.casimirMultiplierDistributionAction (measureFromTop ν) α a) S)
    (x : harishChandraSpace R V.toFrechet) (y : V.Space)
    (hy : R.IsDistributionActionValue V.action a (x : V.toFrechet.Space) y) :
    S (x : V.toFrechet.Space) = α.transform (χ ⟨R.casimir Y s, hΩ⟩) • y :=
  B.integrated_casimirMultiplierDistributionAction ν hY hHC x
    (DFunLike.congr_fun (hχ ⟨R.casimir Y s, hΩ⟩) x) α a hS hy

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
