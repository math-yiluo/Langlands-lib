import Langlands.GroupScheme.TorsorInverse
import Langlands.GroupScheme.TorsorTwistProof

/-! # Translation in the groupoid of centralizer torsors -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X] [IsAffineHom H.X.hom]
  (R L : FppfTorsor H)

/-- A choice of contracted product on an arbitrary base. -/
def tensorTorsors : ContractedProduct R L :=
  (ContractedProduct.nonempty twistedTorsorStatement R L).some

/-- Left tensoring on the groupoid of torsors. -/
def tensorBy : FppfTorsor H ⥤ FppfTorsor H where
  obj P := (tensorTorsors R P).Q
  map {P Q} f := (tensorTorsors R P).map (tensorTorsors R Q) (𝟙 R) f
  map_id P := (tensorTorsors R P).map_id
  map_comp {P Q W} f g := by
    simpa only [Category.id_comp] using (tensorTorsors R P).map_comp (tensorTorsors R Q)
      (𝟙 R) f (tensorTorsors R W) (𝟙 R) g

variable {R L}

/-- A trivialization of the first factor gives the unit comparison. -/
def tensorUnit (s : 𝟙_ (Over S) ⟶ R.X) : 𝟭 (FppfTorsor H) ≅ tensorBy R := by
  refine NatIso.ofComponents (fun P => asIso ((tensorTorsors R P).unitHom s)) ?_
  intro P Q f
  change f ≫ (tensorTorsors R Q).unitHom s = (tensorTorsors R P).unitHom s ≫
    (tensorTorsors R P).map (tensorTorsors R Q) (𝟙 R) f
  apply Hom.ext
  apply Iso.ext
  change f.iso.hom ≫ ((tensorTorsors R Q).unitHom s).iso.hom =
    ((tensorTorsors R P).unitHom s).iso.hom ≫
      ((tensorTorsors R P).map (tensorTorsors R Q) (𝟙 R) f).iso.hom
  rw [ContractedProduct.comp_unitHom, ← Category.id_comp ((tensorTorsors R P).unitHom s).iso.hom,
    ContractedProduct.comp_unitHom, Category.assoc, ContractedProduct.lift_map]
  simp only [show (𝟙 R : R ⟶ R).iso.hom = 𝟙 _ from rfl, Category.comp_id, Category.id_comp]

/-- Associating the three representatives intertwines the two translations. -/
def tensorAssoc (D : ContractedProduct R L) : tensorBy D.Q ≅ tensorBy L ⋙ tensorBy R := by
  let A := fun P => D.associator (tensorTorsors D.Q P) (tensorTorsors L P)
    (tensorTorsors R (tensorTorsors L P).Q)
  refine NatIso.ofComponents (fun P => asIso (A P)) ?_
  intro P Q f
  apply Hom.ext
  apply Iso.ext
  let W := tensorTorsors D.Q P
  let W' := tensorTorsors D.Q Q
  let U := tensorTorsors L P
  let U' := tensorTorsors L Q
  let V := tensorTorsors R U.Q
  let V' := tensorTorsors R U'.Q
  change (W.map W' (𝟙 D.Q) f).iso.hom ≫ (D.associator W' U' V').iso.hom =
    (D.associator W U V).iso.hom ≫ (V.map V' (𝟙 R) (U.map U' (𝟙 L) f)).iso.hom
  apply D.triple_ext W
  intro T r l p
  rw [ContractedProduct.lift_map_assoc, ContractedProduct.lift_associator_assoc,
    ContractedProduct.lift_map, Category.assoc (lift l p), ContractedProduct.lift_map]
  change lift ((lift r l ≫ D.q) ≫ 𝟙 _) (p ≫ f.iso.hom) ≫ W'.q ≫
    (D.associator W' U' V').iso.hom =
    lift (r ≫ 𝟙 _) (lift (l ≫ 𝟙 _) (p ≫ f.iso.hom) ≫ U'.q) ≫ V'.q
  rw [Category.comp_id, Category.comp_id, Category.comp_id, ContractedProduct.lift_associator]

variable (R) [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

/-- Translation by a torsor has inverse translation by its opposite. -/
def tensorEquivalence : FppfTorsor H ≌ FppfTorsor H := by
  let D := tensorTorsors R.inverse R
  let E := tensorTorsors R R.inverse
  let s : 𝟙_ (Over S) ⟶ D.Q.X := (1 : 𝟙_ (Over S) ⟶ H.X) ≫ (R.evaluation D).iso.inv
  exact CategoryTheory.Equivalence.mk (tensorBy R) (tensorBy R.inverse)
    (tensorUnit (R := D.Q) s ≪≫ tensorAssoc D)
    (tensorUnit (R := E.Q) (s ≫ (D.braiding E).iso.hom) ≪≫ tensorAssoc E).symm

end Langlands.Ngo.Hitchin.DiscProduct
