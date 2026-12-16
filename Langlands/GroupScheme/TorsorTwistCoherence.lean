import Langlands.GroupScheme.TorsorProductMaps
import Langlands.GroupScheme.TorsorTwistAssociator

/-! # Coherence of the action by twisting -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S}

lemma Hom.comp_isoHom {X Y Z : FppfTorsor G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).iso.hom = f.iso.hom ≫ g.iso.hom := rfl

lemma Hom.id_isoHom (X : FppfTorsor G) : (Hom.iso (𝟙 X)).hom = 𝟙 X.X := rfl

variable {P P' P'' I : FppfTorsor H}

namespace ContractedProduct

variable (A : ContractedProduct P I) (s : 𝟙_ (Over S) ⟶ I.X)

/-- Insert the chosen section on the right. -/
def rightUnitHom : P ⟶ A.Q :=
  EquivariantMap.toHom (Q := A.Q) ⟨lift (𝟙 P.X) (toUnit P.X ≫ s) ≫ A.q, by
    intro T h p
    simp only [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc, A.smul_left]⟩

@[reassoc] lemma comp_rightUnitHom {T : Over S} (p : T ⟶ P.X) :
    p ≫ (A.rightUnitHom s).iso.hom = lift p (toUnit T ≫ s) ≫ A.q := by
  change p ≫ lift (𝟙 P.X) (toUnit P.X ≫ s) ≫ A.q = _
  rw [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc]

end ContractedProduct

namespace TwistedTorsor

attribute [local instance] residualAction

variable [IsCommMonObj H.X] {R R' : FppfTorsor G} [ModObj H.X R.X] [ModObj H.X R'.X]

theorem map_compatible (D : TwistedTorsor P R) (E : TwistedTorsor P' R')
    (u : P ⟶ P') (v : R ⟶ R') (hv : Compatible H v) :
    Compatible H (D.map E u v hv) := by
  intro T h z
  apply D.isTwist.local_lift_ext z
  intro Z t p r he
  rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc, ← he,
    D.residual_smul, Category.assoc, Category.assoc, lift_map, lift_map, hv, E.residual_smul]

theorem unitHom_compatible (U : TwistedTorsor I R) (s : 𝟙_ (Over S) ⟶ I.X) :
    Compatible H (U.unitHom s) := by
  intro T h r
  rw [comp_unitHom, comp_unitHom, U.residual_smul]

omit [IsCommMonObj H.X] in
theorem unitHom_naturality (U : TwistedTorsor I R) (U' : TwistedTorsor I R')
    (s : 𝟙_ (Over S) ⟶ I.X) (v : R ⟶ R') (hv : Compatible H v) :
    U.unitHom s ≫ U.map U' (𝟙 I) v hv = v ≫ U'.unitHom s := by
  apply Hom.ext
  apply Iso.ext
  rw [Hom.comp_isoHom, Hom.comp_isoHom]
  suffices ∀ {T : Over S} (r : T ⟶ R.X),
      r ≫ (U.unitHom s).iso.hom ≫ (U.map U' (𝟙 I) v hv).iso.hom =
        r ≫ v.iso.hom ≫ (U'.unitHom s).iso.hom by
    simpa only [Category.id_comp] using this (𝟙 R.X)
  intro T r
  rw [comp_unitHom_assoc, lift_map, Hom.id_isoHom, Category.comp_id, ← Category.assoc r,
    comp_unitHom]

/-- Inserting the section of the middle factor before or after reassociation
gives the same arrow. -/
theorem triangle (A : ContractedProduct P I) (W : TwistedTorsor A.Q R)
    (U : TwistedTorsor I R) (V : TwistedTorsor P U.Q) (D : TwistedTorsor P R)
    (s : 𝟙_ (Over S) ⟶ I.X) :
    D.map W (A.rightUnitHom s) (𝟙 R) (Compatible.id H R) ≫ associator A W U V =
      D.map V (𝟙 P) (U.unitHom s) (U.unitHom_compatible s) := by
  apply Hom.ext
  apply Iso.ext
  apply D.isTwist.hom_ext
  intro T p r
  rw [Hom.comp_isoHom, lift_map_assoc, lift_map, A.comp_rightUnitHom, U.comp_unitHom,
    Hom.id_isoHom, Hom.id_isoHom, Category.comp_id, Category.comp_id, lift_associator]

theorem associator_naturality {B B' : FppfTorsor H}
    (A : ContractedProduct P P') (W : TwistedTorsor A.Q R)
    (U : TwistedTorsor P' R) (V : TwistedTorsor P U.Q)
    (A' : ContractedProduct B B') (W' : TwistedTorsor A'.Q R')
    (U' : TwistedTorsor B' R') (V' : TwistedTorsor B U'.Q)
    (u : P ⟶ B) (u' : P' ⟶ B') (v : R ⟶ R') (hv : Compatible H v) :
    W.map W' (A.map A' u u') v hv ≫ associator A' W' U' V' =
      associator A W U V ≫ V.map V' u (U.map U' u' v hv) (U.map_compatible U' u' v hv) := by
  apply Hom.ext
  apply Iso.ext
  apply triple_ext A W
  intro T p p' r
  simp only [Hom.comp_isoHom, lift_map_assoc, lift_associator_assoc, lift_map, Category.assoc,
    ContractedProduct.lift_map, lift_associator]

section Pentagon

variable (A : ContractedProduct P P') (B : ContractedProduct A.Q P'')
  (C : ContractedProduct P' P'') (D : ContractedProduct P C.Q)
  (W : TwistedTorsor B.Q R) (W' : TwistedTorsor D.Q R)
  (U : TwistedTorsor P'' R) (V : TwistedTorsor A.Q U.Q)
  (M : TwistedTorsor C.Q R) (N : TwistedTorsor P' U.Q)
  (L : TwistedTorsor P M.Q) (O : TwistedTorsor P N.Q)

/-- Coherence for three twisting torsors and one torsor being twisted. -/
theorem pentagon :
    associator B W U V ≫ associator A V N O =
      W.map W' (A.associator B C D) (𝟙 R) (Compatible.id H R) ≫
        associator D W' M L ≫
          L.map O (𝟙 P) (associator C M U N) (associator_compatible C M U N) := by
  apply Hom.ext
  apply Iso.ext
  apply triple_ext B W
  intro T z p'' r
  apply A.local_lift_ext z
  intro Z t p p' e
  rw [comp_lift_assoc, comp_lift_assoc, comp_lift_assoc, comp_lift_assoc, ← e]
  simp only [Hom.comp_isoHom, Hom.id_isoHom, lift_map_assoc, lift_associator_assoc, lift_map,
    Category.assoc, Category.comp_id, ContractedProduct.lift_associator, lift_associator]

end Pentagon

end TwistedTorsor
end Langlands.GroupScheme.FppfTorsor
