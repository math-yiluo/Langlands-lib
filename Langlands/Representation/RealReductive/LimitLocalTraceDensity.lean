import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.FullSliceLocalTraceDensity
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

/-- The germ of `Θ` at each regular point is the right central derivative of a
smooth representative of the product of the seed character and the finite-dimensional trace. -/
def IsLocalTensorCharacterDerivative (F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] (θ : R.zeroGroup → ℂ) (z : R.envelopingCenter)
    (Θ : G → ℂ) : Prop :=
  ∀ x ∈ R.regularSet, ∃ U : Opens G, x ∈ U ∧ (U : Set G) ⊆ R.regularSet ∧
    ∃ q : ManifoldTestFunction I G,
      (∀ g : R.zeroGroup, (g : G) ∈ U →
        q.val g = θ g * Matrix.trace (F.finiteDimensionalMatrix g)) ∧
      EqOn Θ (rightRegularTestEnvelopingAction (R.chartEnvelopingHom z.val) q).val U

namespace RealReductiveGroup

set_option backward.isDefEq.respectTransparency false in
/-- A connected limit with trace-class integrated actions has a regular local trace
density obtained by right central differentiation of its tensor character. The seed
and tensor factor can be fixed before specifying the finite family of comparison characters. -/
theorem exists_limitLocalRegularTraceDensity [ConnectedSpace G]
    {ν : Measure R.zeroGroup} [ν.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ}
    {δ : HilbertRepresentation.{v, w} G}
    (hR : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ)
    (hTrace : ∀ f : TestFunction R χ, IsTraceClass (integratedOperator δ ν f)) :
    ∃ (mu : 𝔱 →ₗ[ℝ] ℂ) (π F : HilbertRepresentation.{v, w} G)
      (hfin : FiniteDimensional ℂ F.Space) (θ : R.zeroGroup → ℂ)
      (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
      (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
      letI := hfin
      R.IsAnalyticallyIntegral 𝔱 mu ∧ R.IsDominant 𝔱 Δ mu ∧
      R.IsRegularParameter 𝔱 (lam + mu) ∧ IsRegularCharacterFunction π χ ν θ ∧
      R.IsDiscreteSeriesCharacterFormula 𝔱 (lam + mu) θ ∧
      F.IsIrreducible ∧ IsHarishChandraModuleOf R F.toFrechet ρF dF ∧
      (∃ f : harishChandraSpace R F.toFrechet, f ≠ 0 ∧
        (∀ X : 𝔱, dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f = (-mu X) • f) ∧
        ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0) ∧
      ∀ {J : Type i} [Finite J] (ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ),
        ∃ (z : R.envelopingCenter) (Θ : G → ℂ),
          R.compactCartanCentralCharacter h𝔱 hΔ lam z = 1 ∧
          (∀ j, ψ j ≠ R.compactCartanCentralCharacter h𝔱 hΔ lam → ψ j z = 0) ∧
          IsLocalRegularTraceDensity δ χ ν Θ ∧ IsLocalTensorCharacterDerivative F θ z Θ := by
  let canonical : MeasurableSpace R.zeroGroup := inferInstance
  have hcanonical : canonical = borel R.zeroGroup := BorelSpace.measurable_eq
  obtain ⟨_, _, _, _, mu, hint, hdom, hreg, seedMeas, seedBorel, m, π, hseed,
    F, hfin, hFirr, χ₀, hχ₀, ρδ, dδ, ρπ, dπ, ρF, dF, hδ, hπ, hF, hlow, himage⟩ := hlim
  have hmeas : seedMeas = canonical := seedBorel.measurable_eq.trans hcanonical.symm
  subst seedMeas
  let := hfin
  let : m.IsHaarMeasure := hseed.2.2.2.1
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱
  have hirr := hseed.2.2.2.2.1
  have hunit : π.IsUnitary := fun g => hseed.2.2.2.2.2.1.1 ⟨g, h₀.symm ▸ Subgroup.mem_top g⟩
  obtain ⟨η, θ, hθ, hθformula⟩ := hseed.2.2.2.2.2.2
  have hθν := hθ.of_isHaarMeasure (μ' := ν) π
  have hχtest {f : G → ℂ} (hf : f ∈ TestFunction R χ) : f ∈ TestFunction R η :=
    (R.mem_testFunction_of_fullSlice h₀ hs).mpr ((R.mem_testFunction_of_fullSlice h₀ hs).mp hf)
  have hθν' : IsRegularCharacterFunction π χ ν θ :=
    ⟨hθν.1, fun f hf => hθν.2.1 f (hχtest hf), fun f hf => hθν.2.2 f (hχtest hf)⟩
  have hχeq := (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter
    h𝔱 hΔ lam χ₀).mp hχ₀
  rw [hχeq] at himage
  refine ⟨mu, π, F, hfin, θ, ρF, dF, hint, hdom, hreg, hθν', hθformula, hFirr, hF, hlow, ?_⟩
  intro J _ ψ
  obtain ⟨p⟩ := nonempty_tensoringCharacterProjector hseed hδ hπ hF
    (R.compactCartanCentralCharacter h𝔱 hΔ lam) ψ himage
  obtain ⟨Θ, hΘ, hΘderiv⟩ := p.exists_isLocalRegularTraceDensity hR h₀ hs hδ hirr hunit hθν' hTrace
  exact ⟨p.centerElement, Θ, p.character_eq_one, p.comparison_eq_zero, hΘ, hΘderiv⟩

end RealReductiveGroup

end Langlands.RealReductive
