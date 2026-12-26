import Langlands.Endoscopy.Generic.OrdinaryRows
import Langlands.Endoscopy.Generic.TensorCharts
import Langlands.Endoscopy.Tempered.DiscriminantRayStatement
import Langlands.TraceFormula.PiOrbitalProductFormula
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Localizing ordinary transfer at an invariant of the identity -/

noncomputable section
set_option autoImplicit false
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration BaseChange
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h k i j l m n p

namespace ChartRows

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {I : Type i}
    (T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I)

/-- The stabilizer and quotient measure after moving a group representative. -/
def transported (y w : G) :
    Σ S : Subgroup G, Σ a : MeasurableSpace (LeftQuotient S), @Measure _ a :=
  ⟨twistedCentralizer (MonoidHom.id G) (twistedConj (MonoidHom.id G) w y), _,
    (T.quotientMeasure y).map (twistedQuotientConj (MonoidHom.id G) w y)⟩

/-- Compare weights, measures and one point in each rational orbit. The
element `w` changes the group representative, then `u` moves both points
into the chart. -/
def Corresponds {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Y : Type} [TopologicalSpace Y]
    [AddCommGroup Y] [Module F Y] [MulAction G Y]
    (e : OpenPartialHomeomorph Y G) (d : ℕ) (γ : I) (t : Fˣ) (A : OrbitRow μ Y) : Prop :=
  ∃ σ : Fin A.count ≃ T.Rep γ, ∀ i,
    let y := T.rep γ (σ i)
    let x := A.term i
    T.factor γ y = dilationRadius t ^ d * x.weight ∧
    ∃ w : G, x.quotientMeasure = transported T y w ∧
    ∃ u : G, t ^ 2 • (u⁻¹ • x.x) ∈ e.source ∧
      e (t ^ 2 • (u⁻¹ • x.x)) = twistedConj (MonoidHom.id G) u (twistedConj (MonoidHom.id G) w y)

def Converges : Prop :=
  ∀ γ j (f : SchwartzBruhat G), Integrable
    (twistedOrbitFunction (MonoidHom.id G) (T.rep γ j) f) (T.quotientMeasure (T.rep γ j))

/-- Weighted orbital sum as a distribution on the whole group. -/
def distribution (h : Converges T) (γ : I) : Distribution G :=
  ∑ j, T.factor γ (T.rep γ j) • orbitalIntegralLinear (T.rep γ j)
    (T.quotientMeasure (T.rep γ j)) (h γ j)

end ChartRows

open ChartRows

/-- An invariant continuous at the identity localizes the matching equations.
The comparison at one point of each orbit suffices for all the chart tests. -/
def ChartTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
    {I : Type i} (T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I)
    (L : TwistedTransferDatum.{h,i,l} H (MonoidHom.id H) I)
    (R : TwistedTransferDatum.{k,i,m} K (MonoidHom.id K) I)
    (hL : Converges L) (hR : Converges R)
    {Y Z P : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace P]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [AddCommGroup P] [Module F P]
    [MulAction G Y] [MulAction H Z] [MulAction K P]
    [SMulCommClass G F Y] [SMulCommClass H F Z] [SMulCommClass K F P]
    {Q : Type n} (X : Q → OrbitRow μ Y) (A : Q → OrbitRow ν Z) (B : Q → OrbitRow ρ P)
    (e : OpenPartialHomeomorph Y G) (a : OpenPartialHomeomorph Z H) (b : OpenPartialHomeomorph P K)
    (d r s : ℕ), ConjugacyChart e → ConjugacyChart a → ConjugacyChart b →
    ∀ {C : Type p} [TopologicalSpace C] (c : I → C) (v : G → C) (v' : H × K → C) (U : Set C),
    ContinuousAt v 1 → ContinuousAt v' 1 → v' 1 = v 1 → U ∈ 𝓝 (v 1) →
    (∀ γ j g, v (g⁻¹ * T.rep γ j * g) = c γ) →
    (∀ γ j k h z, v' (h⁻¹ * L.rep γ j * h, z⁻¹ * R.rep γ k * z) = c γ) →
    (∀ γ, c γ ∈ U → ∀ t : Fˣ, ∃ q, Corresponds T e d γ t (X q) ∧
      Corresponds L a r γ t (A q) ∧ Corresponds R b s γ t (B q)) →
    FactorNeighborhoods (F := F) X A B e a b d r s (fun f g => ∀ γ,
      ordinarySum T γ f = Distribution.tensor (distribution L hL γ) (distribution R hR γ) g)

end Langlands.Endoscopy.Tempered
