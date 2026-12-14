import Langlands.Representation.RealReductive.LimitLocalTraceDensity
import Langlands.Representation.RealReductive.ConnectedLimitTrace
import Langlands.Representation.RealReductive.DiscreteSeriesRayGrowth
import Langlands.Representation.RealReductive.DiscreteSeriesCasimirRepresentative

/-! # Central projectors with a fixed discrete-series character -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Central projection of a fixed tensor character, with arbitrary finite
families of comparison characters in the universe of the Lie algebra. -/
def HasSeedProjectors (δ F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
    (χ : R.splitComponent →* ℂˣ) [mS : MeasurableSpace R.zeroGroup] [bS : BorelSpace R.zeroGroup]
    (ν : Measure R.zeroGroup) (θ : R.zeroGroup → ℂ) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ {J : Type u} [Finite J] (ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ),
    ∃ (z : R.envelopingCenter) (Θ : G → ℂ),
      ξ z = 1 ∧ (∀ j, ψ j ≠ ξ → ψ j z = 0) ∧
      IsLocalRegularTraceDensity δ χ ν Θ ∧ IsLocalTensorCharacterDerivative F θ z Θ


variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [SecondCountableTopology G] [mS : MeasurableSpace R.zeroGroup] [bS : BorelSpace R.zeroGroup]

set_option maxHeartbeats 2000000 in
/-- The projectors may be chosen using a single discrete-series character
satisfying the growth and Casimir hypotheses of the wall argument. -/
theorem exists_limitSeedProjectors (ν : Measure R.zeroGroup) [ν.IsHaarMeasure]
    (χ : R.splitComponent →* ℂˣ) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ} {δ : HilbertRepresentation.{v, w} G}
    (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) (h₀ : R.zeroGroup = ⊤) :
    ∃ (mu : 𝔱 →ₗ[ℝ] ℂ) (π F : HilbertRepresentation.{v, w} G)
      (hfin : FiniteDimensional ℂ F.Space) (θ : R.zeroGroup → ℂ)
      (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
      (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
      letI := hfin
      R.IsAnalyticallyIntegral 𝔱 mu ∧ R.IsDominant 𝔱 Δ mu ∧
      R.IsRegularParameter 𝔱 (lam + mu) ∧ R.IsHarishChandraParameter 𝔱 (lam + mu) ∧
      π.IsIrreducible ∧ π.IsUnitary ∧ IsRegularCharacterFunction π χ ν θ ∧
      R.IsDiscreteSeriesCharacterFormula 𝔱 (lam + mu) θ ∧
      R.HasPolynomialWeylBound (θ ∘ (R.fullSliceEquiv h₀).symm) ∧
      R.HasRegularCasimirRepresentative (θ ∘ (R.fullSliceEquiv h₀).symm) ∧
      F.IsIrreducible ∧ IsHarishChandraModuleOf R F.toFrechet ρF dF ∧
      (∃ f : harishChandraSpace R F.toFrechet, f ≠ 0 ∧
        (∀ X : 𝔱, dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f = (-mu X) • f) ∧
        ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0) ∧
      R.HasSeedProjectors δ F χ ν θ (R.compactCartanCentralCharacter hlim.1 hlim.2.2.1 lam) := by
  have hspace : mS = borel R.zeroGroup := bS.measurable_eq
  subst mS
  have hTrace := hlim.traceClass (χ := χ) ν
  have hR := R.isInnerType_of_connectedSpace
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1
  let canonical : MeasurableSpace R.zeroGroup := inferInstance
  have hcanonical : canonical = borel R.zeroGroup := BorelSpace.measurable_eq
  obtain ⟨ht, _, hΔ, _, mu, hint, hdom, hreg, seedMeas, seedBorel, m, π, hseed,
    F, hfin, hFirr, χ₀, hχ₀, ρδ, dδ, ρπ, dπ, ρF, dF, hδ, hπ, hF, hlow, himage⟩ := hlim
  have hmeas : seedMeas = canonical := seedBorel.measurable_eq.trans hcanonical.symm
  subst seedMeas
  let := hfin
  let : m.IsHaarMeasure := hseed.2.2.2.1
  have hirr := hseed.2.2.2.2.1
  have hdisc := hseed.2.2.2.2.2.1
  have hunit : π.IsUnitary := fun g => hdisc.1 ⟨g, h₀.symm ▸ Subgroup.mem_top g⟩
  obtain ⟨η, θ, hθ, hformula⟩ := hseed.2.2.2.2.2.2
  have hgrowth := R.hasPolynomialWeylBound_of_discreteSeries hR h₀ hs hirr hdisc hθ
  have hcas := R.hasRegularCasimirRepresentative_of_discreteSeries h₀ hs hirr hdisc hθ
  have hν := hθ.of_isHaarMeasure (μ' := ν) π
  have htest {f : G → ℂ} (hf : f ∈ TestFunction R χ) : f ∈ TestFunction R η :=
    (R.mem_testFunction_of_fullSlice h₀ hs).mpr ((R.mem_testFunction_of_fullSlice h₀ hs).mp hf)
  have hθν : IsRegularCharacterFunction π χ ν θ :=
    ⟨hν.1, fun f hf => hν.2.1 f (htest hf), fun f hf => hν.2.2 f (htest hf)⟩
  refine ⟨mu, π, F, hfin, θ, ρF, dF, hint, hdom, hreg, hseed.2.1, hirr, hunit,
    hθν, hformula, hgrowth, hcas, hFirr, hF, hlow, ?_⟩
  rw [(R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter
    ht hΔ lam χ₀).mp hχ₀] at himage
  intro J _ ψ
  obtain ⟨p⟩ := nonempty_tensoringCharacterProjector hseed hδ hπ hF
    (R.compactCartanCentralCharacter ht hΔ lam) ψ himage
  obtain ⟨Θ, hΘ, hder⟩ := p.exists_isLocalRegularTraceDensity hR h₀ hs hδ hirr hunit hθν hTrace
  exact ⟨p.centerElement, Θ, p.character_eq_one, p.comparison_eq_zero, hΘ, hder⟩

end Langlands.RealReductive.RealReductiveGroup
