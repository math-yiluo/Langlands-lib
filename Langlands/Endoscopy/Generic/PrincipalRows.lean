import Langlands.Endoscopy.Generic.TwistedChartTransfer
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement

/-! # Principal transfer from weighted orbital rows -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange Filter
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x i r f z k l y a b

/-- Identify the measured quotient for each nonempty chart orbit with the
corresponding quotient for a Lie orbital term after dilation. -/
def ChartOrbit.Presents {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : Type x} [AddCommGroup X] [Module F X] [TopologicalSpace X] [MulAction H X]
    {e : OpenPartialHomeomorph X H} {J : Type r}
    (o : J → Option (ChartOrbit ν e)) (κ : J → ℂ) (t : Fˣ) (d : ℕ) (a : ℂ)
    (A : OrbitRow ν X) : Prop :=
  ∃ ι : Fin A.count ↪ J, (∀ j, j ∉ Set.range ι → o j = none) ∧
    ∀ m, ∃ p, o (ι m) = some p ∧
      κ (ι m) = a * dilationRadius t ^ d * (A.term m).weight ∧
      letI := (A.term m).space
      ∃ σ : LeftQuotient (MulAction.stabilizer H (A.term m).x) ≃ᵐ
          LeftQuotient (twistedCentralizer (MonoidHom.id H) p.m),
        MeasurePreserving σ (A.term m).ν p.quotient ∧
        ∀ j : H, p.orbit (σ (Quotient.mk _ j)) = t ^ 2 • (j⁻¹ • (A.term m).x)

/-- The two group equations for the principal comparison, with a common
family of distributions on the intermediate space. -/
def PrincipalRowsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (ν : Measure H) [ν.IsHaarMeasure]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ τ : ℝ) (c : ℂ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (u : SchwartzBruhat G)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MulAction H X]
    (e : OpenPartialHomeomorph X H) (t : ℕ → Fˣ) (d : ℕ)
    {I : Type i} (T : TwistedTransferDatum.{g,i,r} G θ.toMonoidHom I)
    (o : ∀ i, T.Rep i → Option (ChartOrbit ν e)) (κ : ∀ i, T.Rep i → ℂ)
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {η : Measure K}
    {Z : Type z} [TopologicalSpace Z] [MulAction K Z]
    {L : Type l} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] {ν₀ : Measure L}
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction L Y]
    (e' : OpenPartialHomeomorph Y L) (d' rank : ℕ)
    (M : ℕ → SchwartzBruhat Y → SchwartzBruhat L)
    (π : Module.End ℂ (SchwartzBruhat L)) (SO : I → Distribution L)
    {R : Type a} {S : Type b} (A : R → OrbitRow ν X) (B : R → OrbitRow η Z)
    (B' : S → OrbitRow η Z) (C : S → OrbitRow ν₀ Y),
    Continuous θ → Continuous ι → TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
    0 < δ → 0 ∈ e.source → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    T.IsNormalized μ → ChartOrbit.Compatible (θ := θ) T ι V δ τ c o κ →
    Module.finrank F X = d + rank → Module.finrank F Y = d' + rank →
    (∀ y, ∀ᶠ n in atTop, InChart e' (regularDilation d' (t n) y) (M n y)) →
    (∀ y, ∀ W ∈ 𝓝 (1 : L), ∀ᶠ n in atTop, Function.support (M n y) ⊆ W) →
    (∃ W ∈ 𝓝 (1 : L), ∀ᶠ n in atTop, ∀ i, ∃ (r : R) (s : S) (a b : ℂ) (v : (C s).Classes),
      ChartOrbit.Presents (o i) (κ i) (t n) d a (A r) ∧
      a • (B r).value = b • (B' s).value ∧
      (∀ j, (v j).InChartAt e' d' (t n)) ∧
      ∀ f : SchwartzBruhat L, Function.support f ⊆ W → SO i (π f) = b * (C s).groupValue v f) →
    let m := c * ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ)
    ∃ U : ℕ → I → Distribution Z,
      (∀ x z, LieMatches A B x z → ∀ᶠ n in atTop,
        T.Matches (U n) (tensorLift e P u (regularDilation d (t n) x)) z) ∧
      (∀ z y, LieMatches B' C z y → ∀ᶠ n in atTop, ∀ i, SO i (π (M n (m • y))) = U n i z)

end Langlands.Endoscopy.Generic
