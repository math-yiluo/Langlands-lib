import Langlands.Stabilization.Local.Weighted.Expansions.SpectralRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.TwistBlocks
import Langlands.Representation.Category.Basic

/-! # Spectral restriction for finite-length characters -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open BaseChange MeasureTheory HarmonicAnalysis

universe u v w z

/-- The restriction on spectral distributions also computes the trace
for every admissible finite-length ambient representation. When the
restricted action splits into permuted blocks, only fixed blocks occur. -/
def FiniteRestrictionStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SigmaCompactSpace G] [SigmaCompactSpace H]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure],
    ∃! L : Submodule.span ℂ (ambientCharacters.{u,v} dh) →ₗ[ℂ] Distribution G,
      LinearMap.range L = twistedSpectrum.{u,v} dg θ ∧
      ∀ (J : SmoothRep.{0,u,v} ℂ H) (ha : J.IsAdmissible), J.HasFiniteLength →
        ∃ (hr : IsAdmissible (J.representation.comp A.i))
          (hm : Character.distribution dh J.representation ha ∈
            Submodule.span ℂ (ambientCharacters.{u,v} dh)),
          L ⟨_, hm⟩ = twistedDistribution dg (J.representation.comp A.i) hr
            (J.representation A.t) ∧
          ∀ (U : J ≃ₗ[ℂ] J), U.toLinearMap = J.representation A.t →
            ∀ B : TwistBlocks.{u,v,w,z} (J.representation.comp A.i) U,
              L ⟨_, hm⟩ =
                ∑ i ∈ B.fixed, twistedDistribution dg (B.rep i) (B.adm i) (B.diagonal i)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FiniteRestrictionStatement
