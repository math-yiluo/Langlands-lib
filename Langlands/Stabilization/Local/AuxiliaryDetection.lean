import Langlands.Stabilization.Local.AuxiliarySum
import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram

/-! # Detection by and of the auxiliary orbital sums -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme HarmonicAnalysis Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- Inversion for X.3.5 (1), including the criterion for a class with prescribed
multipliers on the elliptic coordinates to vanish. -/
def AuxiliarySeparation : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)
    (laws : DescentLaws.{u}), NonarchimedeanStatement (Z.diagram laws) (Z.rows laws) →
    ∀ x y : Z.X.tests.Q,
      (x = y ↔ ∀ (e : Z.Ell) (p : (Z.main e).N.rows (Z.Y (Z.top e)).E),
        auxiliaryValue (Z.main e) p x = auxiliaryValue (Z.main e) p y) ∧
      ∀ s : ∀ e : Z.Ell, (Z.main e).N.rows (Z.Y (Z.top e)).E → ℂ,
        (∀ e p, auxiliaryValue (Z.main e) p x = s e p * auxiliaryValue (Z.main e) p y) →
        (x = 0 ↔ ∀ e p, s e p ≠ 0 → auxiliaryValue (Z.main e) p y = 0)

/-- A sufficient geometric condition for prescribing an auxiliary value on
an ambient constant term with arbitrarily small test support. -/
def AuxiliaryInterpolation : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F} {Y : StableSpace F}
    (L : SourceLevi G M) (laws : DescentLaws.{u}) (A : LocalMatching M Y) (p : A.N.rows Y.E),
    let R := NormData.consistent (A.reps p)
    let a := fun i : ↥R.reps => L.L.chart.j i.val.val
    (∀ i : ↥R.reps, i.val ∈ L.L.regular) → ∀ i : ↥R.reps,
      (rationalTwist G.α).centralizer (a i) ≤ G.D.ω.ker →
      (∀ j, (rationalTwist G.α).IsConjugate ⊤ (a j) (a i) → j = i) →
      ∀ U : Set (rationalPoints G.G), IsOpen U → a i ∈ U →
      ∀ z : ℂ, ∃ f : SchwartzBruhat (rationalPoints G.G), Function.support f ⊆ U ∧
        auxiliaryValue A p (L.constant laws (G.tests.classOf f)) = z

/-- The nonarchimedean separation and test calculations of X.3.5 and X.7.7. -/
def AuxiliaryDetectionStatement : Prop := AuxiliarySeparation.{u,w} ∧ AuxiliaryInterpolation.{u}

end Langlands.Stabilization.Local
