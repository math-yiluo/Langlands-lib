import Langlands.Endoscopy.CoTempered.AubertComparisonStatement

/-! # Aubert duality of induced representations: maps, subcategories and charts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory

section Naturality
variable {C : Type*} [Category C] {C' : Type*} [Category C']
  {D : C ⥤ C} {DL : C' ⥤ C'} {I I' : C' ⥤ C}

/-- Under a natural isomorphism `N : I ⋙ D ≅ DL ⋙ I'`, the image under `D` of the map
induced through `I` by `f`, read through the components of `N`, is the map induced
through `I'` by `DL.map f`. -/
theorem dualMap_inductionIso (N : I ⋙ D ≅ DL ⋙ I') {X Y : C'} (f : X ⟶ Y) :
    dualMap D (N.app X) (N.app Y) (I.map f) = I'.map (DL.map f) := by
  have h : D.map (I.map f) ≫ N.hom.app Y = N.hom.app X ≫ I'.map (DL.map f) :=
    N.hom.naturality f
  simp only [dualMap, Iso.app_hom, Iso.app_inv, h, Iso.inv_hom_id_app_assoc]

/-- The condition `dualE` of an `AubertPiece` whose tempered extension is induced:
if the target identification `ιZ ≪≫ μ` is the component of `N`, the map `E = I.map e`
is carried to the map induced by `DL.map e`. -/
theorem dualMap_inductionIso_of_eq (N : I ⋙ D ≅ DL ⋙ I') {X Y : C'} (e : X ⟶ Y)
    {Z : C} (ιZ : D.obj (I.obj Y) ≅ Z) (μ : Z ≅ I'.obj (DL.obj Y))
    (hZ : ιZ ≪≫ μ = N.app Y) :
    dualMap D (N.app X) (ιZ ≪≫ μ) (I.map e) = I'.map (DL.map e) := by
  rw [hZ]
  exact dualMap_inductionIso N e

end Naturality

section Subcategory
variable {C : Type*} [Category C] {C' : Type*} [Category C']
  (Q : ObjectProperty C) (QL : ObjectProperty C')
  {D : C ⥤ C} {DL : C' ⥤ C'} {I I' : C' ⥤ C}

/-- A natural isomorphism `QL.ι ⋙ I ⋙ D ≅ QL.ι ⋙ DL ⋙ I'` on the objects satisfying
`QL`, between functors preserving the properties `Q` and `QL`, as a natural
isomorphism between the induced functors of full subcategories. -/
def liftInductionIso (hD : ∀ X, Q X → Q (D.obj X)) (hDL : ∀ X, QL X → QL (DL.obj X))
    (hI : ∀ X, QL X → Q (I.obj X)) (hI' : ∀ X, QL X → Q (I'.obj X))
    (N : QL.ι ⋙ I ⋙ D ≅ QL.ι ⋙ DL ⋙ I') :
    Q.lift (QL.ι ⋙ I) (fun X => hI X.obj X.property) ⋙
        Q.lift (Q.ι ⋙ D) (fun X => hD X.obj X.property) ≅
      QL.lift (QL.ι ⋙ DL) (fun X => hDL X.obj X.property) ⋙
        Q.lift (QL.ι ⋙ I') (fun X => hI' X.obj X.property) :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (N.app X))
    (fun f => ObjectProperty.hom_ext _ (N.hom.naturality f))

end Subcategory

section Chart
variable {C : Type*} [Category C] {C' : Type*} [Category C']
  {E : Type*} [Category E] {E' : Type*} [Category E']
  (ε : C ≌ E) (ε' : C' ≌ E') (QL : ObjectProperty C')
  {D : C ⥤ C} {DL : C' ⥤ C'} {I I' : C' ⥤ C} {J J' : E' ⥤ E}

/-- An induction functor `J` matching `I` across the equivalences, as in
`I ⋙ ε.functor ≅ ε'.functor ⋙ J`, also matches it through the inverses. -/
def inverseInductionIso (α : I ⋙ ε.functor ≅ ε'.functor ⋙ J) :
    J ⋙ ε.inverse ≅ ε'.inverse ⋙ I :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight ε'.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ε'.inverse
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft I ε.unitIso.symm ≪≫
        Functor.rightUnitor I)

/-- The transport of `QL` across `ε'`: the objects whose image under the inverse
satisfies `QL`. -/
abbrev transportProperty : ObjectProperty E' := fun X => QL (ε'.inverse.obj X)

/-- The passage from the transported subcategory back to `QL`. -/
abbrev transportBack : (transportProperty ε' QL).FullSubcategory ⥤ QL.FullSubcategory :=
  QL.lift ((transportProperty ε' QL).ι ⋙ ε'.inverse) (fun X => X.property)

/-- Transport of an opposite-induction isomorphism across equivalences: from
`QL.ι ⋙ I ⋙ D ≅ QL.ι ⋙ DL ⋙ I'` and inductions `J`, `J'` matching `I`, `I'` across
`ε`, `ε'`, the conjugated functors `ε.inverse ⋙ D ⋙ ε.functor` and
`ε'.inverse ⋙ DL ⋙ ε'.functor` satisfy the same relation with `J`, `J'` on the
transported subcategory. -/
def transportInductionIso (α : I ⋙ ε.functor ≅ ε'.functor ⋙ J)
    (α' : I' ⋙ ε.functor ≅ ε'.functor ⋙ J')
    (N : QL.ι ⋙ I ⋙ D ≅ QL.ι ⋙ DL ⋙ I') :
    (transportProperty ε' QL).ι ⋙ J ⋙ (ε.inverse ⋙ D ⋙ ε.functor) ≅
      (transportProperty ε' QL).ι ⋙ (ε'.inverse ⋙ DL ⋙ ε'.functor) ⋙ J' :=
  Functor.isoWhiskerLeft (transportProperty ε' QL).ι
      (Functor.isoWhiskerRight (inverseInductionIso ε ε' α) (D ⋙ ε.functor)) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (transportBack ε' QL) N) ε.functor ≪≫
    Functor.isoWhiskerLeft ((transportBack ε' QL) ⋙ QL.ι ⋙ DL) α'

end Chart

end Langlands.Endoscopy.CoTempered
