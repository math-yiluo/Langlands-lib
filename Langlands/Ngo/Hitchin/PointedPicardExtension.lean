import Langlands.Ngo.Hitchin.PointedPicardSheaves
import Langlands.AlgebraicGeometry.EtaleFamilyComponentMap
import Langlands.GroupScheme.TorsorExtension

/-!
# Extension of structure group and the map of Picard component sheaves

For compatible regular torus charts, the projection of Ngô §5.5
acts on all geometric classes by extension from the neutral group.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Topology
open Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u v w d e

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left}
  {J J' : CommGroupScheme C.left} (i : J' ⟶ J)

/-- Under the regular torus charts the coefficient map acts by the
identity on the values of characters. -/
def CompatibleTorusCharts {M : Type w} [AddCommGroup M]
    (H' : RegularTorusChart rs π P J' M) (H : RegularTorusChart rs π P J M) : Prop :=
  ∀ {V : Over C.left} (E : RegularTorusFrame rs π P V) (g : V ⟶ J'.X),
    H.ev E (g ≫ (CommGroupScheme.groupHom i).hom.hom) = H'.ev E g

/-- Homomorphisms between the individual geometric groups. -/
abbrev GeometricComponentHom {Y : Scheme.{u}}
    (A B : Geometric Y → AddCommGrpCat.{u+1}) := ∀ t, A t →+ B t

/-- On each geometric curve, every torsor admits an extension along
the specialized group map, and every such extension has the specified
component class. -/
def IsPicardExtensionMap [Smooth J.X.hom] [Smooth J'.X.hom] (a : Parameter X C A)
    (h' : GeometricCentralizersAffine X J' a) (h : GeometricCentralizersAffine X J a)
    (f : GeometricComponentHom (geometricPicardGroup X J' a h') (geometricPicardGroup X J a h)) :
    Prop :=
  ∀ t : Geometric A.left,
    let U := Over.mk t.s
    let Y := testCurve X A U
    let H' := testCentralizer X J' a U
    let H := testCentralizer X J a U
    let j : H' ⟶ H := (CommGroupScheme.baseChange (testParameter X a U).left).map i
    ∀ F' : FppfTorsor H'.toGrp,
      (∃ F : FppfTorsor H.toGrp, Nonempty (FppfTorsor.Along (CommGroupScheme.groupHom j) F' F)) ∧
      ∀ F : FppfTorsor H.toGrp, FppfTorsor.Along (CommGroupScheme.groupHom j) F' F →
        f t (picardClass Y H' F') = picardClass Y H F

/-- The geometric extensions are well-defined on components, preserve
the cocharacter labels and give the quotient map of sheaves. -/
def PointedPicardExtensionStatement : Prop :=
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
    ∀ (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [Smooth J'.X.hom]
      [IsAffineHom J.X.hom] (i : J' ⟶ J),
      IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
    ∀ (I : Type v) (M : Type w) [AddCommGroup M] (N : Type u) [AddCommGroup N]
      [Module.Free ℤ N] [Module.Finite ℤ N] (R : RootDatum I M N)
      (D : PicardModel X rs π P c z b w R J) (D' : PicardModel X rs π P c z b w R J'),
      CompatibleTorusCharts i D'.chart D.chart →
    ∀ (S' : FrontierStratification S.left) (G : Type d) [Group G] [Finite G]
      (ρ : Representation ℤ G N) (K : Type e) [Field K] [IsAlgClosed K] [CharZero K]
      (W₀ : (Multiplicative N →* Kˣ) → Subgroup G)
      (F : S'.Index → Subgroup G × Subgroup G), Monotone F →
    let p := F ∘ S'.label
    HasDualImage (A := S) p D'.q (fun Q =>
      (Local.fixedDualPoints (ρ.comp Q.2.subtype) K : Set (Multiplicative N →* Kˣ))) →
    HasDualImage (A := S) p D.q (componentDualPoints ρ W₀) →
    (∃! f, IsPicardExtensionMap i c D'.affine D.affine f) ∧
    ∀ f, IsPicardExtensionMap i c D'.affine D.affine f →
      (∀ t ν, f t (D'.q t ν) = D.q t ν) ∧
      (∃! g : neutralComponentSheaf ρ p ⟶ componentSheaf ρ W₀ p,
        RealizesMap (picardFamilies X J' c D'.affine) (picardFamilies X J c D.affine)
          D'.q D.q f g) ∧
      ∀ g : neutralComponentSheaf ρ p ⟶ componentSheaf ρ W₀ p,
        RealizesMap (picardFamilies X J' c D'.affine) (picardFamilies X J c D.affine)
          D'.q D.q f g ↔
        Epi g ∧ Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection
            (neutralRelations ρ ∘ p) ≫ g =
          Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection (componentRelations ρ W₀ ∘ p)

end Langlands.Ngo.Hitchin
