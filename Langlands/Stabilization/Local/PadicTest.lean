import Langlands.Stabilization.Local.PadicDensity

/-! # Detecting transferred constant terms by allowed tests in X.7.7 -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted Epsilon
open HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : SourceSpace F} {Y : StableSpace F}
  {Z : Type w} [TopologicalSpace Z] (Q : OrbitParameter G.α Z) (X : Set Z)

/-- A rational match strongly regular also in the ambient group, with
ambient parameter outside the exceptional set. -/
def RegularMatch (L : SourceLevi G M) (A : LocalMatching M Y) (p : A.N.rows Y.E) : Prop :=
  ∃ i : L.L.regular, i.val.val ∈ A.N.locus Y.E p.val ∧ Q.value (L.L.ambient i).val ∉ X

/-- Prescribe an auxiliary integral by a test supported over an arbitrarily
small parameter neighborhood. Simultaneously kill all rows disjoint from
that neighborhood whose rational matches are ambient strongly regular. -/
def Prescribe : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F} {Y : StableSpace F}
    (L : SourceLevi G M) (A : LocalMatching M Y) (p : A.N.rows Y.E)
    {Z : Type w} [TopologicalSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    (Q : OrbitParameter G.α Z) (X : Set Z), IsClosed X →
    ∀ (laws : DescentLaws.{0}) (i : L.L.regular), i.val.val ∈ A.N.locus Y.E p.val →
    Q.value (L.L.ambient i).val ∉ X → ∀ W : Set Z, IsOpen W → Q.value (L.L.ambient i).val ∈ W →
    ∀ a : ℂ, ∃ f : SchwartzBruhat (rationalPoints G.G),
      Function.support f ⊆ Q.value ⁻¹' (W \ X) ∧
      G.tests.classOf f ∈ tests00 G.tests (sourceTests G.d Q).index X ∧
      auxiliaryValue A p (L.constant laws (G.tests.classOf f)) = a ∧
      ∀ {V : StableSpace F} (B : LocalMatching M V) (r : B.N.rows V.E),
        (∀ j : Regular M.α, j.val ∈ B.N.locus V.E r.val →
          j ∈ L.L.regular ∧ Q.value (L.L.chart.j j.val) ∉ W) →
        auxiliaryValue B r (L.constant laws (G.tests.classOf f)) = 0

/-- A sufficient condition for the local alternative used in the density argument. -/
def Detection : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type w} [TopologicalSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    (Q : OrbitParameter G.α Z) (X : Set Z), IsClosed X →
    ∀ laws : DescentLaws.{0},
    (∀ e (p : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E),
      RegularMatch Q X L (C.E.levi e).pair p ∨
        ∀ᶠ r in 𝓝 p, (C.E.levi e).pair.N.locus (C.E.levi e).Y.E r.val = ∅) →
    LocalCondition C (sourceTests G.d Q).index X laws

def TestStatement : Prop := Prescribe.{w} ∧ Detection.{w}

end Langlands.Stabilization.Local.PadicKey
