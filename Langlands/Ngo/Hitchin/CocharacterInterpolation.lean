import Langlands.Ngo.Hitchin.MarkedModificationBaseChange
import Langlands.Ngo.Hitchin.RegularTorusChart
import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# Cocharacter transitions for the pointed family

The local modification giving a geometric component in Ngô §4.10 is
expressed by its values on every character. Proposition 5.5.1 uses one
such transition per cocharacter on a square of the entire pointed family.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u v w

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
  (rs : C.left.Opens) (π : T ⟶ C) (P : Over X.left) {J : CommGroupScheme C.left}
  (a : Parameter X C A) (x : A ⟶ X) (b : A.left ⟶ T.left) (w : A.left ⟶ P.left)

/-- An adapted square with the specified two lifts along the mark. -/
structure FramedModification where
  Q : ModificationSquare (family X A).left
  D : MarkedModification (mark X x) Q
  E : RegularTorusFrame rs π P ((Over.map a.left).obj Q.D)
  toral : D.d ≫ E.b = b
  outer : D.d ≫ E.w = w

variable {rs π P} {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  (R : RootDatum I M N) (H : RegularTorusChart rs π P J M)

/-- Character formula for the transition of cocharacter `ν` on the overlap. -/
def HasCocharacterValues (D : FramedModification X rs π P a x b w)
    (ν : N) (g : D.Q.K ⟶ (centralizer X J a).X) : Prop :=
  ∀ χ : M, H.chart X a D.Q.K (D.E.restrict ((Over.map a.left).map D.Q.j)) g
    (Multiplicative.ofAdd χ) = D.D.u ^ (R.toPerfPair χ ν)

variable [Smooth J.X.hom] (h : GeometricCentralizersAffine X J a)
  (q : GeometricComponentMaps (geometricPicardGroup X J a h) N)

/-- The pointwise description by modifications, using the specialized lifts
at each geometric point. No square of the whole family occurs here. -/
def MatchesGeometricModifications : Prop :=
  ∀ p : Geometric A.left,
    let U := Over.mk p.s
    ∀ (D : FramedModification X rs π P (testParameter X a U) (testProjection A U ≫ x)
      (p.s ≫ b) (p.s ≫ w)) (ν : N)
      (g : D.Q.K ⟶ (testCentralizer X J a U).X) (F : picardTest X J a U),
      HasCocharacterValues X (testParameter X a U) (testProjection A U ≫ x)
        (p.s ≫ b) (p.s ≫ w) R H D ν g →
      FppfTorsor.IsModification D.Q.i D.Q.j g F →
        picardClass (testCurve X A U) (testCentralizer X J a U) F = q p ν

/-- One framed square works simultaneously for all cocharacters and all
geometric tests. -/
def InterpolatesByCocharacters : Prop :=
  ∃ (D : FramedModification X rs π P a x b w) (g : N → (D.Q.K ⟶ (centralizer X J a).X)),
    (∀ ν, HasCocharacterValues X a x b w R H D ν (g ν)) ∧
      GivesGeometricClasses X J a h q D.Q g

/-- The pointwise modification formula on the pointed base interpolates
by cocharacter transitions on a single square of the family. -/
def CocharacterInterpolationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (A : Over (Spec (CommRingCat.of k))) (T C : Over X.left)
    (π : T ⟶ C) (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (P : Over X.left) [Etale P.hom] (a : Parameter X C A)
    (x : Over.mk (𝟙 _) ⟶ X) (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
    let S := pointedSpace X rs a π x
    let c := pointedParameter X rs a π x
    let z := fixedMark X x S
    let b := pointedToralLift X rs a π x
    let w := S.hom ≫ r
    ∀ (J : CommGroupScheme C.left) [Smooth J.X.hom]
      (I : Type v) (M : Type w) [AddCommGroup M] (N : Type u) [AddCommGroup N]
      (R : RootDatum I M N) (H : RegularTorusChart rs π P J M)
      (h : GeometricCentralizersAffine X J c)
      (q : GeometricComponentMaps (geometricPicardGroup X J c h) N),
      MatchesGeometricModifications X c z b w R H h q →
        InterpolatesByCocharacters X c z b w R H h q

end Langlands.Ngo.Hitchin
