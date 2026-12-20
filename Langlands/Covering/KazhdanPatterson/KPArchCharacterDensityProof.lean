import Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityStatement
import Langlands.Covering.KazhdanPatterson.KPArchMatrixChartProof
import Langlands.Covering.KazhdanPatterson.KPCoverHarishChandraProof
import Langlands.Representation.Archimedean.FiniteCoverTopology
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.MaximalCompactProof
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

/-! # Trace densities in arbitrary Lie group charts on archimedean covers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Archimedean Langlands.RealReductive Langlands.Global Langlands.LinearLieGroup
open Langlands.Analysis Langlands.Analysis.OperatorIdeals MeasureTheory
open Set Filter _root_.Topology
open scoped Manifold ContDiff
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace ArchDensity
variable {A : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

private theorem inner (ht : R.hull = ⊤) (hs : Function.Surjective R.toUnits) :
    R.IsInnerType := by
  apply connectedRealPointsInnerType A G R
  refine ⟨(MonoidHom.range_eq_top.mpr hs).trans ht.symm, ?_⟩
  intro p hp hz u _
  let val : R.hull → A := fun x => ((x : Aˣ) : A)
  have ho : IsOpenEmbedding val := by
    have hh : IsOpen (R.hull : Set Aˣ) := by rw [ht, Subgroup.coe_top]; exact isOpen_univ
    exact Units.isOpenEmbedding_val.comp hh.isOpenEmbedding_subtypeVal
  let := ho.locallyConnectedSpace
  have hn : val '' connectedComponent (1 : R.hull) ∈ 𝓝 (1 : A) :=
    (ho.isOpenMap _ isOpen_connectedComponent).mem_nhds ⟨1, mem_connectedComponent, rfl⟩
  have hp₀ : p =ᶠ[𝓝 (1 : A)] fun _ => 0 := by
    filter_upwards [hn] with x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact hz g hg
  exact congrFun ((analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id hp)
    |>.eq_of_eventuallyEq analyticOnNhd_const hp₀) (u : A)

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (p : Γ →* G) (hp : IsFiniteCentralCover p)

include hp in
private theorem maximal : Langlands.CompactIwasawa.IsMaximalCompact
    (R.maximalCompact.comap p) := by
  refine ⟨R.isCompact_coverMaximalCompact p hp, ?_⟩
  intro L hL hle
  have he : L.map p = R.maximalCompact := by
    apply R.isMaximalCompact.2
    · rw [Subgroup.coe_map]
      exact hL.image hp.isLocalHomeomorph.continuous
    intro y hy
    obtain ⟨x, rfl⟩ := hp.surjective y
    exact ⟨x, hle hy, rfl⟩
  exact le_antisymm (Subgroup.map_le_iff_le_comap.mp he.le) hle

include hp in
private theorem density (hR : R.IsInnerType)
    [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (μ : Measure Γ) [μ.IsHaarMeasure]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ]
    (π : IrreducibleUnitaryHilbertRepresentation.{0,0} Γ (R.maximalCompact.comap p)) :
    ∃ Θ : Γ → ℂ, LocallyIntegrable Θ μ ∧
    ∀ b : ManifoldTestFunction 𝓘(ℝ, E) Γ,
      IsTraceClass (π.integratedAction 𝓘(ℝ, E) μ b) ∧
      operatorTrace (π.integratedAction 𝓘(ℝ, E) μ b) = ∫ x, b.val x * Θ x ∂μ := by
  have : LocallyCompactSpace Γ := ChartedSpace.locallyCompactSpace E Γ
  let := R.coverChartedSpace p hp
  have := R.lieGroup_cover p hp ∞
  let F := R.lieAlgebra
  have hU := maximal R p hp
  obtain ⟨Θ, hΘ⟩ := harishChandraRegularCharacter F F 𝓘(ℝ, F) Γ
    (kpCoverHarishChandra R hR p hp) _ hU.1 hU.2 μ π
  refine ⟨Θ, ?_, ?_⟩
  · refine RealReductiveGroup.locallyIntegrable_of_integrable_bump_mul (E := F)
      fun φ hφ hc => ?_
    have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (fun x => (φ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp hφ
    exact (hΘ.2.2 ⟨_, hs, hc.comp_left Complex.ofReal_zero⟩).1
  let q : Γ →* Aˣ := R.toUnits.comp p
  have hq : Continuous q := R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous
  obtain ⟨s, ho, h1, hs⟩ := hp.isLocalHomeomorph.isLocallyInjective 1
  have hi : ∃ t ∈ 𝓝 (1 : Γ), Set.InjOn q t :=
    ⟨s, ho.mem_nhds h1, fun _ hx _ hy h => hs hx hy (R.isEmbedding.injective h)⟩
  have hId : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (@id Γ) :=
    (kpArchMatrixChart (E := E) q hq hi id continuous_id).mpr
      ((kpArchMatrixChart (E := F) (F := F) q hq hi id continuous_id).mp contMDiff_id)
  intro b
  let b' : ManifoldTestFunction 𝓘(ℝ, F) Γ :=
    ⟨b.val, b.contMDiff.comp hId, b.hasCompactSupport⟩
  have he : π.integratedAction 𝓘(ℝ, E) μ b = π.integratedAction 𝓘(ℝ, F) μ b' :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [he]
  exact (hΘ.2.2 b').2

end ArchDensity

/-- Regular character densities on the finite cover apply in every Lie group atlas. -/
theorem kpArchCharacterDensity : KPArchCharacterDensityStatement := by
  intro K _ _ r Γ _ _ _ p hp
  let R := infiniteAdelicGLRealReductive K r
  have hR : R.IsInnerType := ArchDensity.inner R rfl (archimedeanGLCoordinates K r).surjective
  have h := ArchDensity.maximal R p hp
  refine ⟨h.1, h.2, ?_⟩
  intro _ _ _ _ μ _ E _ _ _ _ _ π
  exact ArchDensity.density R p hp hR μ E π

end Langlands.KazhdanPatterson
