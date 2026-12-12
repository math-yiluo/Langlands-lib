import Langlands.Representation.RealReductive.LimitLocalTraceDensity
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof

/-! # The compact Cartan formula for a local trace density of a limit -/

noncomputable section

open Filter MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

/-- A local regular trace density with the prescribed compact Cartan formula. -/
def RealReductiveGroup.IsCompactCartanLocalTraceCharacter (R : RealReductiveGroup A G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (μ : Measure R.zeroGroup) (Θ : G → ℂ) : Prop :=
  IsLocalRegularTraceDensity (R := R) δ χ μ Θ ∧
    R.IsCompactCartanCharacterFormula 𝔱 lam Δ (Θ ∘ Subtype.val)

private theorem chartEnvelopingHom_eq (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
    R.chartEnvelopingHom z = R.expChartEnvelopingEquiv z := by
  have h : R.chartEnvelopingHom = R.expChartEnvelopingEquiv.toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      change R.chartEnvelopingHom (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
        R.expChartEnvelopingEquiv (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))
      rw [R.expChartEnvelopingEquiv_ι_tmul, RealReductiveGroup.chartEnvelopingHom,
        UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
      rfl
    | add X Y hX hY => simp only [map_add, hX, hY]
  exact DFunLike.congr_fun h z

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Trace-class slice operators suffice to obtain the compact Cartan character
formula for the local trace density of a limit. -/
theorem RealReductiveGroup.IsLimitOfDiscreteSeries.exists_compactCartanLocalTraceCharacter
    [ConnectedSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
    (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    (hTrace : ∀ f : TestFunction R χ, IsTraceClass (integratedOperator δ μ f)) :
    ∃ Θ : G → ℂ, R.IsCompactCartanLocalTraceCharacter 𝔱 lam Δ δ χ μ Θ := by
  classical
  have h𝔱 : R.IsCompactCartan 𝔱 := hlim.1
  have hΔ : R.IsPositiveSystem 𝔱 Δ := hlim.2.2.1
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱
  have hR := R.isInnerType_of_connectedSpace
  have hdensity := R.exists_limitLocalRegularTraceDensity (ν := μ) (χ := χ) (δ := δ)
    (𝔱 := 𝔱) (Δ := Δ) (lam := lam) hR h𝔱 hΔ hlim hTrace
  obtain ⟨mu, π, F, hfin, θ, ρF, dF, _, hmu, hreg, hθ, hformula, hFirr, hF,
    ⟨f₀, hf₀, hw, hkill⟩, hselect⟩ := hdensity
  let : FiniteDimensional ℂ F.Space := hfin
  have hw₀ : f₀ ∈ R.compactCartanWeightSpace dF (-mu) := R.mem_compactCartanWeightSpace.mpr hw
  obtain ⟨D⟩ := R.nonempty_finiteDimensionalCartanTraceData h𝔱 hΔ hFirr hF hf₀ hw₀ hkill
  obtain ⟨z, Θ, hz, hψ, hΘ, hΘlocal⟩ := hselect
    (fun i => R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam i))
  refine ⟨Θ, hΘ, ?_⟩
  apply R.isCompactCartanCharacterFormula_of_tensorGerms h𝔱 hΔ hlim.2.1 hlim.2.2.2.1
    hmu hreg D hformula z hz hψ
  intro g hg
  obtain ⟨U, hU, hUreg, q, hq, hΘq⟩ := hΘlocal (g : G) hg
  let T (a : R.zeroGroup) := θ a * Matrix.trace (F.finiteDimensionalMatrix (a : G))
  have hq' : Set.EqOn (q : G → ℂ) (T ∘ (R.fullSliceEquiv h₀).symm) U := by
    intro x hx
    exact hq ((R.fullSliceEquiv h₀).symm x) hx
  let Q : FullSliceCharacterTest h₀ T (g : G) := ⟨U, hU, hUreg, q, hq'⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hTensor : IsRegularCharacterFunction (F.tensorFiniteDimensional π) χ μ T :=
    R.isRegularCharacterFunction_tensorFiniteDimensional F h₀ hs hθ
  refine ⟨q, hq'.eventuallyEq_of_mem (U.isOpen.mem_nhds hU),
    Q.isConjugationInvariantNear (hs := hs) hTensor, ?_⟩
  change (rightRegularTestEnvelopingAction (R.expChartEnvelopingEquiv z.val) q).val g = Θ g
  rw [← chartEnvelopingHom_eq]
  exact (hΘq hU).symm

end Langlands.RealReductive
