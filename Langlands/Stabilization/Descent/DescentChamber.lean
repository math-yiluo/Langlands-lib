import Langlands.Stabilization.Descent.DescentSemilinear
import Langlands.Stabilization.Descent.DescentMarks

/-! # Based action on the roots and marked points of the connected centralizer -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open GroupScheme TwistedElliptic DescentBased DescentMarks DescentPinned DescentSemilinear

namespace DescentChamber

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
  [IsAffineHom H.X.hom]

/-- Field points of the root group, for any root of the model. -/
def points {k : Type} [Field k] {J : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom J.X.hom] (P : SplitPinning J) (a : P.rootIndex) : Subgroup (rationalPoints J) :=
  (RelativeRoot.subgroup P.inclusion (P.rootDatum.root a)).carrier (Over.mk (𝟙 _))

/-- The chosen positive chamber is the one cut out by the ambient Borel. -/
def Compatible (A : MW.Frame L) (P : SplitPinning H)
    (e : rationalPoints H ≃* L.connectedPoints q) : Prop :=
  ∀ a, P.base.IsPos a ↔ ∃ y ∈ points P a, y ≠ 1 ∧ (e y).val ∈ MW.borel A.P

/-- The same transport acts on root groups and on the positive and simple roots. -/
def Preserves (P : SplitPinning H) (e : rationalPoints H ≃* L.connectedPoints q)
    (σ : Gal F) (n : Geom L.group) : Prop :=
  ∃ d : RootPairing.Equiv P.rootDatum P.rootDatum,
    (∀ a, P.base.IsPos (d.indexEquiv a) ↔ P.base.IsPos a) ∧
    (∀ a, d.indexEquiv a ∈ P.base.support ↔ a ∈ P.base.support) ∧
    ∀ a, ∀ y ∈ points P a, ∃ z ∈ points P (d.indexEquiv a),
      (e z).val = move σ n (e y).val

end DescentChamber

open DescentChamber

/-- Construct the modified actions from the pinning of the Borel intersection. -/
def DescentChamberStatement : Prop :=
  DescentBasedStatement → DescentSimpleStatement.{0} → DescentExtensionStatement →
  DescentPinnedStatement → DescentMarksStatement.{0} → DescentSemilinearStatement →
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L}
    (p : MW.Parameter A D) (q : Geom L.group), A.T.Represents q p.val.mu →
    ∀ {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} [IsAffineHom H.X.hom]
      (P : SplitPinning H) (e : rationalPoints H ≃* L.connectedPoints q),
      DescentSemilinear.Algebraic e → Torus A P e → Compatible A P e →
      (∀ σ n, Lift p q σ n → Preserves P e σ n) ∧ Orbits p q P e (mark P) ∧
      Actions p q (fun i => (e (mark P i)).val)

end Langlands.Stabilization.Descent
