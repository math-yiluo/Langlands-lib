import Langlands.Stabilization.Local.Weighted.Expansions.OrdinaryRestriction

/-! # Restriction on centralizer quotients and compact invariant tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

section Quotients

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [MeasurableSpace G] [MeasurableSpace H]
  [BorelSpace G] [BorelSpace H] [SecondCountableTopology G] [SecondCountableTopology H]
  {dg : Measure G} {dh : Measure H} {Z : Subgroup G} {T : Subgroup H}

/-- A common extra coordinate for the ambient and stabilizer Haar measures.
The representatives multiply on the left so they need only stabilize the point. -/
structure CommonFactor (i : G →* H) (m : OrbitMeasure dg Z) (n : OrbitMeasure dh T) where
  Y : Type
  [meas : MeasurableSpace Y]
  ρ : Measure Y
  [sfinite : SFinite ρ]
  a : Y → H
  measurable : Measurable a
  mem : ∀ y, a y ∈ T
  cover : ∀ h : H, ∃ y x, h = a y * i x
  group : ∀ f : H → ℝ≥0∞, Measurable f → (∫⁻ h, f h ∂dh) =
    ∫⁻ x, ∫⁻ y, f (a y * i x) ∂ρ ∂dg
  stabilizer : ∀ f : H → ℝ≥0∞, Measurable f → (∫⁻ t : T, f t.val ∂n.dh) =
    ∫⁻ z : Z, ∫⁻ y, f (a y * i z.val) ∂ρ ∂m.dh

attribute [instance] CommonFactor.meas CommonFactor.sfinite

/-- The natural map with the two specified quotient measures. -/
def QuotientComparison (i : G →* H) (m : OrbitMeasure dg Z) (n : OrbitMeasure dh T) : Prop :=
  ∃ e : LeftQuotient Z ≃ᵐ LeftQuotient T, MeasurePreserving e m.ν n.ν ∧
    ∀ x, e (leftQuotientMap Z x) = leftQuotientMap T (i x)

end Quotients

set_option maxHeartbeats 1200000 in
/-- Inclusions of spaces and groups in rational coordinates, with the regular
point comparison data. In the untwisted target the new coordinate may be
chosen among products of powers of the point and central elements. -/
structure CompactInclusion {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X H : SourceSpace F) where
  i : rationalPoints X.G →* rationalPoints H.G
  continuous : Continuous i
  j : rationalPoints X.G → rationalPoints H.G
  closed : Topology.IsClosedEmbedding j
  point : Regular X.α → Regular H.α
  image : ∀ p, (point p).val = j p.val
  conjugate : ∀ p x, j ((rationalTwist X.α).conj x p.val) =
    (rationalTwist H.α).conj (i x) (point p).val
  factor : ∀ p, CommonFactor i (X.D.full p) (H.D.full (point p))
  character : ∀ x, X.D.ω x = H.D.ω (i x)
  trivial : ∀ p y, H.D.ω ((factor p).a y) = 1
  disc : ∀ p, sqrtDiscriminant X.α p.val = sqrtDiscriminant H.α (point p).val

set_option maxHeartbeats 1500000 in
/-- III.2.3(3) and the compact restriction of III.2.4. Equality on orbital
forms is expressed with the two rational component indices. -/
def CentralizerRestrictionStatement : Prop :=
  (∀ {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [MeasurableSpace G] [MeasurableSpace H]
    [BorelSpace G] [BorelSpace H] [SecondCountableTopology G] [SecondCountableTopology H]
    [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
    {dg : Measure G} {dh : Measure H} [dg.IsHaarMeasure] [dh.IsHaarMeasure]
    {Z : Subgroup G} {T : Subgroup H} (i : G →* H) (m : OrbitMeasure dg Z) (n : OrbitMeasure dh T),
    Continuous i → (∀ x, i x ∈ T ↔ x ∈ Z) → CommonFactor i m n → QuotientComparison i m n) ∧
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X H : SourceSpace F} (A : CompactInclusion X H),
    (∀ p, QuotientComparison A.i (X.D.full p) (H.D.full (A.point p))) ∧
    ∃ D : TestRestriction X H, D.i = A.i ∧ D.j = A.j ∧
      ∀ p (v : H.tests.Q), (X.D.index p : ℂ)⁻¹ * X.tests.eval p (D.res v) =
        (H.D.index (A.point p) : ℂ)⁻¹ * H.tests.eval (A.point p) v

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralizerRestrictionStatement
