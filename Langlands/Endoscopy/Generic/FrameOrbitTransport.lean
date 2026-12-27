import Langlands.Endoscopy.Generic.PrincipalAdjoint
import Langlands.Endoscopy.Tempered.FrameMassStatement

/-! # Comparing orbital integrals by local stabilizer coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction Filter
open scoped _root_.Topology

universe g y b

/-- If the stabilizer charts agree locally after transport, their two mass
coefficients give the inverse scaling of orbital integration. Equal masses
suffice for exact transport of the stabilizer Haar measures. -/
def FrameOrbitTransportStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    {V : Type b} [Zero V] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
    [TotallyDisconnectedSpace V] [MeasurableSpace V]
    (A B : OrbitTerm μ Y) (c : G ≃ₜ* G) (h : G) (E : Y → Y)
    (e e' : Y → G) (C C' : V → Y) (db : Measure V)
    [db.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts db] (r s : ℂ),
    μ.map c = μ → Function.Injective E → (∀ j : G, E (j • A.x) = c j • E A.x) →
    E A.x = h⁻¹ • B.x →
    (∀ᶠ v in 𝓝 (0 : V), h * c (e (C v)) * h⁻¹ = e' (C' v)) →
    A.FrameMass e C db r → B.FrameMass e' C' db s → r ≠ 0 →
    (r = s → OrbitTransport A B c h) ∧
    ∀ f g : SchwartzBruhat Y, (∀ y ∈ orbit G A.x, f y = g (E y)) →
      r * A.integral f = s * B.integral g

end Langlands.Endoscopy.Generic
