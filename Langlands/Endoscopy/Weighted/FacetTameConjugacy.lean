import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # A tame conjugator in the simply connected cover -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Move the chart torus to a given rational maximal torus by a tame point
of the simply connected cover of the derived group. -/
def FacetTameConjugacyStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k}, C.Realizes t →
  ∀ {H J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    (d : H ⟶ C.G) (π : J ⟶ H), IsSimplyConnectedDerivedCover d π →
  ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    (i : T.toGrp ⟶ C.G), IsMaximalTorus i →
    ∃ x : GeometricLie.Points (SeparableClosure F) J,
      (∀ σ ∈ B.tameField.fixingSubgroup, σ • x = x) ∧
      Set.range (C.rechart (x ≫ (π ≫ d).hom.hom)).point =
        Set.range (fun y : GeometricLie.Points (SeparableClosure F) T.toGrp => y ≫ i.hom.hom)

end Langlands.Endoscopy.Weighted.Facet
