import Langlands.Endoscopy.Weighted.ParabolicComparison

/-! # The compact Levi factor in the unipotent measure formula -/

noncomputable section
open MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t m n

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {D : ParabolicMeasures B C A H}
  {E : Type t} [MeasurableSpace E] {J : Type m} [MeasurableSpace J]
  {N : Type n} [MeasurableSpace N]

/-- The measure formula on the Levi quotient, a compact average and an
identification of the radical variable with the Iwasawa coordinate. -/
structure LeviAverage (D : ParabolicMeasures B C A H)
    (dy : Measure J) (ν : Measure E) (dn : Measure N) where
  L : Subgroup M
  compact : IsCompact (L : Set M)
  inside : ∀ l : L, D.P.i l.val ∈ D.P.K
  normalizes : ∀ (l : L) (u : D.P.U), (D.P.i l.val)⁻¹ * u.val * D.P.i l.val ∈ D.P.U
  dl : Measure L
  [finite : IsFiniteMeasure dl]
  l : J → L
  k : J → D.P.K
  joint : MeasurePreserving (fun y => (l y, k y)) dy (dl.prod D.P.dk)
  r : E → M
  levi : MeasurePreserving (fun p : E × L => leftQuotientMap A (r p.1 * p.2.val))
    (ν.prod dl) D.l.ν
  s : N → D.P.U
  radical : MeasurePreserving s dn D.P.du

attribute [instance] LeviAverage.finite

namespace LeviAverage
variable {dy : Measure J} {ν : Measure E} {dn : Measure N} (V : LeviAverage D dy ν dn)

/-- The radical has to move by the inverse Levi conjugation in the
reference parabolic, even when the Levi factor drops out of the quotient. -/
def marginal (p : J × E × N) : LeftQuotient A × D.P.U :=
  (leftQuotientMap A (V.r p.2.1 * (V.l p.1).val),
    ⟨_, V.normalizes (V.l p.1) (V.s p.2.2)⟩)

def source (p : J × E × N) : D.Source :=
  let q := V.marginal p
  (q.1, q.2, (⟨_, V.inside (V.l p.1)⟩ : D.P.K)⁻¹ * V.k p.1)

def quotient (p : J × E × N) : LeftQuotient H :=
  leftQuotientMap H (D.P.i (V.r p.2.1) * (V.s p.2.2).val * (V.k p.1).val)

end LeviAverage

/-- Simultaneous pushforwards, with the compact volume retained in the
reference marginal. The two quotient maps agree pointwise. -/
def RaoQuotientStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {D : ParabolicMeasures B C A H} {E : Type t} [MeasurableSpace E]
    {J : Type m} [MeasurableSpace J] {N : Type n} [MeasurableSpace N]
    {dy : Measure J} [IsFiniteMeasure dy] {ν : Measure E} [SigmaFinite ν]
    {dn : Measure N} [SigmaFinite dn] (V : LeviAverage D dy ν dn),
    let ρ := dy.prod (ν.prod dn)
    MeasurePreserving V.source ρ D.product ∧
    (∀ p, D.quotient (V.source p) = V.quotient p) ∧
    MeasurePreserving V.quotient ρ D.r.ν ∧ MeasurePreserving V.marginal ρ D.marginal

end Langlands.Endoscopy.Weighted.Unramified
