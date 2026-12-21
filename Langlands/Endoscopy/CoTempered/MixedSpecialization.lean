import Langlands.Endoscopy.CoTempered.FourProducts
import Langlands.Endoscopy.CoTempered.MixedIntegral
import Langlands.Endoscopy.CoTempered.TraceGamma

/-! # The diagram on the mixed family of standard exponents -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory Mixed Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor

universe u g r m n

set_option maxHeartbeats 2200000 in
/-- A specialization criterion with four products on a generic imaginary
locus, two separate integrals and a single nonvanishing test. -/
def MixedSpecializationStatement : Prop :=
  NormalizedProductOnStatement.{g,r} →
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {K : OpenSubgroup G} {b : ℕ+} {k : ℕ} {e : Fin k → ℝ}
    {Y : UpperSeries.{g,r} b k K} (H : Y.Presentations e) (J : Y.Images e)
    (g₀ : Parameters b k → ℂ),
    AnalyticOnNhd ℂ g₀ Set.univ → (∃ p, g₀ p ≠ 0) →
    (∀ p, (∀ i, (p i).re = 0) → g₀ p ≠ 0 →
      H.common p * poles (H.roots.map Euler.factor) p ≠ 0 →
      Nonempty (Y.rectangle p).FourProducts) →
    ∀ {P L N : Subgroup G} {O : OuterParabolic P L N} (R : Reflection O)
      [MeasurableSpace N] [BorelSpace N]
      [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
      [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
      (μN : Measure N) [μN.IsHaarMeasure] (X : StarFactors.{u})
      (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
      {l : ℕ} (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) l)
      (I : G → InversionFields X.ψF),
      X.ResidualDual → J.w.rep = R.w → Y.P₀.D.M = R.fine.M → IsClosed (R.fine.M : Set G) →
      J.I.ClearedValues (J.I.translate J.w) J.maximal →
      J.I.RegularMap (J.I.translate J.w) J.maximal → Function.Injective (J.maximal 0) →
      let a := X.maximalMultiplier μ T (I R.w)
      let d := X.refinedMultiplier μ T (I R.w)
      ∀ U : Set ℂ, IsOpen U → U.Nonempty →
        (∀ s ∈ U, a s ≠ 0 → d s ≠ 0 →
          ∃ C : ChamberCoordinates.{g,r,m,n} J.diagram R s, C.Realizes μN (J.bottom s) (a s) (d s)) →
        let D := J.diagram.compact
        let F := D.fiber 0
        ∀ ι : F.Identification, ι.Natural → (∃ f, F.left.vertical (ι.top f) ≠ 0) →
          Commutes ι.top ι.paired F.left.vertical X.ratio ∧
          ∃ c, ExtendsAtZero X.ratio c ∧ c ≠ 0 ∧ D.charts.OnImage J.bottom c ∧
            ∀ f, F.right.vertical (F.sorted f) = c⁻¹ • F.maximal (F.left.vertical f)

end Langlands.Endoscopy.CoTempered.MainDiagram
