import Langlands.Endoscopy.Generic.TwistedOrbitalDescent
import Langlands.Endoscopy.Generic.TwistedIsolation

/-! # Matching tensor lifts by regular Lie orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange Filter
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x i r f z

/-- A regular representative in the fixed group with an equivariant chart on
its orbit. The quotient uses the ordinary centralizer in the fixed group. -/
structure ChartOrbit {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {X : Type x} [TopologicalSpace X] [MulAction H X]
    (ν : Measure H) (e : OpenPartialHomeomorph X H) where
  m : H
  ξ : X
  central : Measure (twistedCentralizer (MonoidHom.id H) m)
  quotient : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) m))
  normalized : IsCentralizerNormalized (MonoidHom.id H) m ν central quotient
  orbit : LeftQuotient (twistedCentralizer (MonoidHom.id H) m) → X
  orbit_mk : ∀ j : H, orbit (Quotient.mk _ j) = j⁻¹ • ξ
  closed : Topology.IsClosedEmbedding orbit
  domain : ∀ j : H, j⁻¹ • ξ ∈ e.source ↔ j⁻¹ * m * j ∈ e.target
  equivariant : ∀ j : H, j⁻¹ • ξ ∈ e.source → e (j⁻¹ • ξ) = j⁻¹ * m * j

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {X : Type x} [TopologicalSpace X] [MulAction H X] {e : OpenPartialHomeomorph X H}
    {θ : MulAut G} {I : Type i}

/-- Ordinary Lie orbital integral on the common centralizer quotient. -/
def ChartOrbit.eval (p : ChartOrbit ν e) (φ : SchwartzBruhat X) : ℂ :=
  ∫ q, φ (p.orbit q) ∂p.quotient

/-- Comparison of representatives, centralizer measures and transfer factors.
`none` labels classes outside the twisted saturation of the descent domain. -/
def ChartOrbit.Compatible (T : TwistedTransferDatum.{g,i,r} G θ.toMonoidHom I)
    (ι : H →* G) (V : Set H) (δ τ : ℝ) (c : ℂ)
    (o : ∀ i, T.Rep i → Option (ChartOrbit ν e)) (κ : ∀ i, T.Rep i → ℂ) : Prop :=
  ∀ i r, match o i r with
    | none => ∀ m ∈ V, ¬IsTwistedConjugate ⊤ θ.toMonoidHom (ι m) (T.rep i r)
    | some p => p.m ∈ V ∧ T.rep i r = ι p.m ∧
      T.factor i (ι p.m) = c * (Real.sqrt δ * Real.sqrt τ : ℝ) * κ i r ∧
      ∃ a : twistedCentralizer (MonoidHom.id H) p.m ≃ₜ* twistedCentralizer θ.toMonoidHom (ι p.m),
        (∀ z, (a z).val = ι z.val) ∧ MeasurePreserving a p.central (T.centralizerMeasure (ι p.m))

end

/-- A standard Lie matching identity on small dilates gives the twisted
matching input of `PrincipalDescentStatement` for the tensor chart. -/
def TwistedChartTransferStatement : Prop :=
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
    (e : OpenPartialHomeomorph X H) (t : ℕ → Fˣ) (k : ℕ)
    {I : Type i} (T : TwistedTransferDatum.{g,i,r} G θ.toMonoidHom I)
    (o : ∀ i, T.Rep i → Option (ChartOrbit ν e)) (κ : ∀ i, T.Rep i → ℂ)
    {Z : Type z} [TopologicalSpace Z] (U : ℕ → I → Distribution Z)
    (φ : SchwartzBruhat X) (w : SchwartzBruhat Z),
    Continuous θ → Continuous ι → TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
    0 < δ → 0 ∈ e.source → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    T.IsNormalized μ → ChartOrbit.Compatible (θ := θ) T ι V δ τ c o κ →
    let R := fun n => regularDilation k (t n) φ
    let d := Real.sqrt τ / Real.sqrt δ
    (∀ᶠ n in atTop, ∀ i, U n i w = ∑ r, κ i r *
        ((o i r).elim 0 fun p => p.eval (R n))) →
    ∀ᶠ n in atTop, T.Matches (fun i => (c * d) • U n i) (tensorLift e P u (R n)) w

end Langlands.Endoscopy.Generic
