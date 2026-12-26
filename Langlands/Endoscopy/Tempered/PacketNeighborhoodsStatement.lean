import Langlands.Endoscopy.Tempered.PacketChartStatement
import Langlands.Endoscopy.Tempered.ChartClassesStatement
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits

/-! # Ordered matching on neighborhoods and simultaneous square dilations -/

noncomputable section
set_option autoImplicit false
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Generic MeasureTheory HarmonicAnalysis
open TraceFormula QuotientIntegration BaseChange MulAction Weighted

universe u v w i g r o a h j k l n p

/-- A bijection of rows after square dilation, retaining the quotient
measures and including the discriminant power in the weights. -/
def OrbitRow.Rescales {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [TopologicalSpace Y] [AddCommGroup Y] [Module F Y] [MulAction G Y]
    (A B : OrbitRow μ Y) (d : ℕ) (t : Fˣ) : Prop :=
  ∃ σ : Fin A.count ≃ Fin B.count, ∀ i,
    (B.term (σ i)).x = t ^ 2 • (A.term i).x ∧
    (B.term (σ i)).quotientMeasure = (A.term i).quotientMeasure ∧
    (B.term (σ i)).weight = dilationRadius t ^ d * (A.term i).weight

/-- Before any dilation, the chart identifies the Lie fiber with the group
classes in its image. The coefficient function on the Lie fiber gives both
sets of weights there. -/
def ChartRows.Fiber {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G} {I : Type i}
    (T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I)
    {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (e : OpenPartialHomeomorph Y G) (γ : I) (A : OrbitRow μ Y) : Prop :=
  (∀ i, (A.term i).UnitVolume) ∧
  (∀ j, ∃ k : HasLargestCompactOpenSubgroup
    (twistedCentralizer (MonoidHom.id G) (T.rep γ j)), T.centralizerMeasure (T.rep γ j) = k.haar) ∧
  (∀ j j' (v : G), v⁻¹ * T.rep γ j * v = T.rep γ j' → j = j') ∧
  (∀ i, ∃ u : G, u⁻¹ • (A.term i).x ∈ e.source) ∧
  (∀ j, ∃ v : G, v⁻¹ * T.rep γ j * v ∈ e.target) ∧
  ∃ (V : Set Y) (w : Y → ℂ),
    LieOrbitRepresentatives G V (fun i => (A.term i).x) ∧
    (∀ i (u : G), u⁻¹ • (A.term i).x ∈ V ∧ w (u⁻¹ • (A.term i).x) = (A.term i).weight) ∧
    (∀ x ∈ e.source, x ∈ V ↔ ∃ j, ∃ v : G, v⁻¹ * T.rep γ j * v = e x) ∧
    (∀ x ∈ e.source, ∀ j (v : G), v⁻¹ * T.rep γ j * v = e x → T.factor γ (T.rep γ j) = w x)

open TablePlace ChartRows

set_option maxHeartbeats 1800000 in
/-- An undilated comparison of the three regular fibers gives matching
neighborhoods and a common ray for the ordered tensor test. -/
def PacketNeighborhoodsStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [SecondCountableTopology P.H] [P.haar.IsHaarMeasure]
    (O : LocalGroup.OrderedOrbits (P.B.group P.x) P.positiveGroup P.negativeGroup)
    {H K : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (ρ : Measure K) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant]
    (c : H ≃ₜ* connected P.positiveGroup) (b : K ≃ₜ* connected P.negativeGroup)
    (T : TwistedTransferDatum.{g,g,j} P.H (MonoidHom.id P.H) O.Regular)
    (L : TwistedTransferDatum.{h,g,k} H (MonoidHom.id H) O.Regular)
    (R : TwistedTransferDatum.{h,g,l} K (MonoidHom.id K) O.Regular),
    (∀ f : SchwartzBruhat (P.B.group P.x).X, Function.support f ⊆ (P.H : Set (P.B.group P.x).X) →
      ∀ s : SchwartzBruhat (P.positiveGroup.X × P.negativeGroup.X),
        Function.support s ⊆ (P.orderedPair : Set (P.positiveGroup.X × P.negativeGroup.X)) →
        (P.pair.transfer.matching _ _ _ P.pair.xi f s ↔ O.Matches f s)) →
    ComponentRows (P.B.group P.x) (.refl _) O.source T →
    ComponentRows P.positiveGroup c O.pos L → ComponentRows P.negativeGroup b O.neg R →
    T.IsNormalized P.haar → L.IsNormalized ν → R.IsNormalized ρ →
    ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [AddCommGroup W] [Module F W]
    [IsModuleTopology F Y] [IsModuleTopology F Z] [IsModuleTopology F W]
    [T2Space Z] [T2Space W] [LocallyCompactSpace Z] [LocallyCompactSpace W]
    [TotallyDisconnectedSpace Z] [TotallyDisconnectedSpace W]
    [MulAction P.H Y] [MulAction H Z] [MulAction K W] [MulAction (H × K) (Z × W)]
    [ContinuousSMul H Z] [ContinuousSMul K W]
    [SMulCommClass P.H F Y] [SMulCommClass H F Z] [SMulCommClass K F W]
    {Q : Type n} (X : Q → OrbitRow P.haar Y) (A : Q → OrbitRow ν Z) (B : Q → OrbitRow ρ W)
    (e : OpenPartialHomeomorph Y P.H) (e₁ : OpenPartialHomeomorph Z H)
    (e₂ : OpenPartialHomeomorph W K) (d r₁ r₂ : ℕ),
    (∀ (g : H × K) (x : Z × W), g • x = (g.1 • x.1, g.2 • x.2)) →
    ConjugacyChart e → ConjugacyChart e₁ → ConjugacyChart e₂ → 1 ∈ e₁.target → 1 ∈ e₂.target →
    (∀ q (t : Fˣ), ∃ q', (X q).Rescales (X q') d t ∧
      (A q).Rescales (A q') r₁ t ∧ (B q).Rescales (B q') r₂ t) →
    ∀ {C : Type p} [TopologicalSpace C] (ξ : O.Regular → C) (v : P.H → C)
    (v' : H × K → C) (U : Set C),
    ContinuousAt v 1 → ContinuousAt v' 1 → v' 1 = v 1 → U ∈ 𝓝 (v 1) →
    (∀ γ j g, v (g⁻¹ * T.rep γ j * g) = ξ γ) →
    (∀ γ j k h z, v' (h⁻¹ * L.rep γ j * h, z⁻¹ * R.rep γ k * z) = ξ γ) →
    (∀ γ, ξ γ ∈ U → ∃ q, Fiber T e γ (X q) ∧ Fiber L e₁ γ (A q) ∧ Fiber R e₂ γ (B q)) →
    (∃ M : Q → OrbitRow (ν.prod ρ) (Z × W), (∀ q, TensorRow (A q) (B q) (M q)) ∧
      OrbitalNeighborhoods X M F e (e₁.prod e₂) d (r₁ + r₂)
        (P.chartMatches (factorChart P.positiveGroup P.negativeGroup c b))) ∧
    ∀ q₀ (s : Fˣ) (m : ℕ), ∃ q, (X q₀).ray d s m = (X q).value ∧
      (A q₀).ray r₁ s m = (A q).value ∧ (B q₀).ray r₂ s m = (B q).value

end Langlands.Endoscopy.Tempered
