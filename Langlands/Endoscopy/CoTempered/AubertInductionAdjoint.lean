import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering

/-! # Duality of induction from duality of its left adjoint -/

noncomputable section

open CategoryTheory

namespace Langlands.Endoscopy.CoTempered

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {M : Type u₂} [Category.{v₂} M]

/-- An endofunctor `D` with `D ⋙ D ≅ 𝟭` as an autoequivalence whose functor and
inverse are both `D`. -/
def involutionEquivalence (D : C ⥤ C) (e : D ⋙ D ≅ 𝟭 C) : C ≌ C :=
  CategoryTheory.Equivalence.mk D D e.symm e

@[simp] theorem involutionEquivalence_functor (D : C ⥤ C) (e : D ⋙ D ≅ 𝟭 C) :
    (involutionEquivalence D e).functor = D := rfl

@[simp] theorem involutionEquivalence_inverse (D : C ⥤ C) (e : D ⋙ D ≅ 𝟭 C) :
    (involutionEquivalence D e).inverse = D := rfl

/-- Let `R ⊣ I` and `R' ⊣ I'` be adjunctions between `C` and `M`, and let `EG`, `EM`
be autoequivalences of `C` and `M`. An isomorphism `EG⁻¹ ⋙ R ≅ R' ⋙ EM⁻¹` of left
adjoints gives an isomorphism `I ⋙ EG ≅ EM ⋙ I'` of right adjoints. -/
def inductionIsoOfJacquetIso (EG : C ≌ C) (EM : M ≌ M) {R R' : C ⥤ M} {I I' : M ⥤ C}
    (adj : R ⊣ I) (adj' : R' ⊣ I') (J : EG.inverse ⋙ R ≅ R' ⋙ EM.inverse) :
    I ⋙ EG.functor ≅ EM.functor ⋙ I' :=
  (EG.symm.toAdjunction.comp adj).rightAdjointUniq
    ((adj'.comp EM.symm.toAdjunction).ofNatIsoLeft J.symm)

/-- The case of involutions: if `DG ⋙ DG ≅ 𝟭`, `DM ⋙ DM ≅ 𝟭`, `R ⊣ I`, `R' ⊣ I'` and
`DG ⋙ R ≅ R' ⋙ DM`, then `I ⋙ DG ≅ DM ⋙ I'`. -/
def inductionIsoOfInvolution (DG : C ⥤ C) (DM : M ⥤ M) (eG : DG ⋙ DG ≅ 𝟭 C)
    (eM : DM ⋙ DM ≅ 𝟭 M) {R R' : C ⥤ M} {I I' : M ⥤ C} (adj : R ⊣ I) (adj' : R' ⊣ I')
    (J : DG ⋙ R ≅ R' ⋙ DM) : I ⋙ DG ≅ DM ⋙ I' :=
  inductionIsoOfJacquetIso (involutionEquivalence DG eG) (involutionEquivalence DM eM)
    adj adj' J

/-- An isomorphism of functors into a full subcategory, from an isomorphism of their
composites with the inclusion. -/
def isoOfCompιIso (P : ObjectProperty C) {A : Type u₃} [Category.{v₃} A]
    {F G : A ⥤ P.FullSubcategory} (e : F ⋙ P.ι ≅ G ⋙ P.ι) : F ≅ G :=
  (P.fullyFaithfulι.whiskeringRight A).preimageIso e

/-- The involutive case on full subcategories `PC` of `C` and `PM` of `M` that all the
functors preserve: the adjunctions are given on the whole categories, while the
involutions and the isomorphism of left adjoints are only required on `PC` and `PM`.
The result is an isomorphism `I ⋙ DG ≅ DM ⋙ I'` on `PM`. -/
def inductionIsoOfInvolutionOn (PC : ObjectProperty C) (PM : ObjectProperty M)
    (DG : C ⥤ C) (DM : M ⥤ M) {R R' : C ⥤ M} {I I' : M ⥤ C}
    (adj : R ⊣ I) (adj' : R' ⊣ I')
    (hR : ∀ X, PC X → PM (R.obj X)) (hR' : ∀ X, PC X → PM (R'.obj X))
    (hI : ∀ Y, PM Y → PC (I.obj Y)) (hI' : ∀ Y, PM Y → PC (I'.obj Y))
    (hDG : ∀ X, PC X → PC (DG.obj X)) (hDM : ∀ Y, PM Y → PM (DM.obj Y))
    (eG : PC.ι ⋙ DG ⋙ DG ≅ PC.ι) (eM : PM.ι ⋙ DM ⋙ DM ≅ PM.ι)
    (J : PC.ι ⋙ DG ⋙ R ≅ PC.ι ⋙ R' ⋙ DM) :
    PM.ι ⋙ I ⋙ DG ≅ PM.ι ⋙ DM ⋙ I' :=
  let Rl := PM.lift (PC.ι ⋙ R) (fun X => hR _ X.2)
  let R'l := PM.lift (PC.ι ⋙ R') (fun X => hR' _ X.2)
  let Il := PC.lift (PM.ι ⋙ I) (fun Y => hI _ Y.2)
  let I'l := PC.lift (PM.ι ⋙ I') (fun Y => hI' _ Y.2)
  let DGl := PC.lift (PC.ι ⋙ DG) (fun X => hDG _ X.2)
  let DMl := PM.lift (PM.ι ⋙ DM) (fun Y => hDM _ Y.2)
  let adjl : Rl ⊣ Il :=
    adj.restrictFullyFaithful PC.fullyFaithfulι PM.fullyFaithfulι (Iso.refl _) (Iso.refl _)
  let adj'l : R'l ⊣ I'l :=
    adj'.restrictFullyFaithful PC.fullyFaithfulι PM.fullyFaithfulι (Iso.refl _) (Iso.refl _)
  let eGl : DGl ⋙ DGl ≅ 𝟭 _ := isoOfCompιIso PC eG
  let eMl : DMl ⋙ DMl ≅ 𝟭 _ := isoOfCompιIso PM eM
  let Jl : DGl ⋙ Rl ≅ R'l ⋙ DMl := isoOfCompιIso PM J
  Functor.isoWhiskerRight (inductionIsoOfInvolution DGl DMl eGl eMl adjl adj'l Jl) PC.ι

end Langlands.Endoscopy.CoTempered
