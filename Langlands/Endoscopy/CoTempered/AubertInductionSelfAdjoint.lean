import Langlands.Endoscopy.CoTempered.AubertInductionAdjoint
import Mathlib.CategoryTheory.Adjunction.Opposites

/-! # Duality of induction from a self-adjoint duality functor -/

noncomputable section

open CategoryTheory

namespace Langlands.Endoscopy.CoTempered

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] {M : Type u₂} [Category.{v₂} M]

/-- A contravariant functor `V : Cᵒᵖ ⥤ C` with a natural isomorphism `𝟭 ≅ V.rightOp ⋙ V`
(a bidual isomorphism) is an anti-equivalence: its functor is `V.rightOp` and its
inverse is `V`. -/
def antiEquivalenceOfBidual (V : Cᵒᵖ ⥤ C) (η : 𝟭 C ≅ V.rightOp ⋙ V) : C ≌ Cᵒᵖ :=
  CategoryTheory.Equivalence.mk V.rightOp V η
    (NatIso.ofComponents (fun X => (η.app X.unop).op)
      (fun f => Quiver.Hom.unop_inj (η.hom.naturality f.unop).symm))

@[simp] theorem antiEquivalenceOfBidual_functor (V : Cᵒᵖ ⥤ C) (η : 𝟭 C ≅ V.rightOp ⋙ V) :
    (antiEquivalenceOfBidual V η).functor = V.rightOp := rfl

@[simp] theorem antiEquivalenceOfBidual_inverse (V : Cᵒᵖ ⥤ C) (η : 𝟭 C ≅ V.rightOp ⋙ V) :
    (antiEquivalenceOfBidual V η).inverse = V := rfl

/-- Let `V` be an anti-equivalence of `C` with bidual isomorphism `η`. If the functor
`D.op ⋙ V : X ↦ V(D X)` is self-adjoint on the right, `(D.op ⋙ V).rightOp ⊣ D.op ⋙ V`,
then `V.rightOp ⋙ D.op ⋙ V : X ↦ V(D(V X))` is a right adjoint of `D`. -/
def adjunctionOfSelfAdjoint (V : Cᵒᵖ ⥤ C) (η : 𝟭 C ≅ V.rightOp ⋙ V) (D : C ⥤ C)
    (s : (D.op ⋙ V).rightOp ⊣ D.op ⋙ V) : D ⊣ V.rightOp ⋙ D.op ⋙ V :=
  (s.comp (antiEquivalenceOfBidual V η).symm.toAdjunction).ofNatIsoLeft
    ((Iso.refl _ : (D.op ⋙ V).rightOp ⋙ V ≅ D ⋙ V.rightOp ⋙ V) ≪≫
      Functor.isoWhiskerLeft D η.symm ≪≫ Functor.rightUnitor D)

/-- Let `R ⊣ I` and `R' ⊣ I'` be adjunctions between `C` and `M`, and let `DG ⊣ EG` and
`DM ⊣ EM` be adjunctions of endofunctors. An isomorphism `DG ⋙ R ≅ R' ⋙ DM` of left
adjoints gives an isomorphism `I ⋙ EG ≅ EM ⋙ I'` of right adjoints. -/
def inductionIsoOfRightAdjoints {DG EG : C ⥤ C} {DM EM : M ⥤ M} (aG : DG ⊣ EG)
    (aM : DM ⊣ EM) {R R' : C ⥤ M} {I I' : M ⥤ C} (adj : R ⊣ I) (adj' : R' ⊣ I')
    (J : DG ⋙ R ≅ R' ⋙ DM) : I ⋙ EG ≅ EM ⋙ I' :=
  (aG.comp adj).rightAdjointUniq ((adj'.comp aM).ofNatIsoLeft J.symm)

/-- Two functors are isomorphic if their composites with an equivalence are. -/
def isoOfEquivalenceCompIso {A : Type u₃} [Category.{v₃} A] {B : Type u₄} [Category.{v₄} B]
    (e : A ≌ B) {F G : B ⥤ C} (h : e.functor ⋙ F ≅ e.functor ⋙ G) : F ≅ G :=
  (Functor.leftUnitor F).symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse h ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso G ≪≫
    Functor.leftUnitor G

/-- **Duality of induction from self-adjoint duality functors.** Let `VC`, `VM` be
anti-equivalences of `C` and `M` with bidual isomorphisms `ηC`, `ηM`, and let `DG`, `DM`
be endofunctors such that `DG.op ⋙ VC` and `DM.op ⋙ VM` are self-adjoint on the right.
Let `R ⊣ I` and `R' ⊣ I'` be adjunctions between `C` and `M`, with an isomorphism
`DG ⋙ R ≅ R' ⋙ DM` of left adjoints, and suppose both `I` and `I'` commute with the
dualities: `I.op ⋙ VC ≅ VM ⋙ I` and `I'.op ⋙ VC ≅ VM ⋙ I'`. Then `I ⋙ DG ≅ DM ⋙ I'`. -/
def inductionIsoOfSelfAdjoint (VC : Cᵒᵖ ⥤ C) (VM : Mᵒᵖ ⥤ M)
    (ηC : 𝟭 C ≅ VC.rightOp ⋙ VC) (ηM : 𝟭 M ≅ VM.rightOp ⋙ VM) {DG : C ⥤ C} {DM : M ⥤ M}
    (sG : (DG.op ⋙ VC).rightOp ⊣ DG.op ⋙ VC) (sM : (DM.op ⋙ VM).rightOp ⊣ DM.op ⋙ VM)
    {R R' : C ⥤ M} {I I' : M ⥤ C} (adj : R ⊣ I) (adj' : R' ⊣ I')
    (J : DG ⋙ R ≅ R' ⋙ DM) (dI : I.op ⋙ VC ≅ VM ⋙ I) (dI' : I'.op ⋙ VC ≅ VM ⋙ I') :
    I ⋙ DG ≅ DM ⋙ I' :=
  let K : I ⋙ VC.rightOp ⋙ DG.op ⋙ VC ≅ (VM.rightOp ⋙ DM.op ⋙ VM) ⋙ I' :=
    inductionIsoOfRightAdjoints (adjunctionOfSelfAdjoint VC ηC DG sG)
      (adjunctionOfSelfAdjoint VM ηM DM sM) adj adj' J
  let a : I ⋙ VC.rightOp ≅ VM.rightOp ⋙ I.op :=
    { hom := NatTrans.rightOp dI.inv
      inv := NatTrans.rightOp dI.hom
      hom_inv_id := by
        ext X
        exact dI.hom_inv_id_app (Opposite.op X)
      inv_hom_id := by
        ext X
        exact dI.inv_hom_id_app (Opposite.op X) }
  let K' : VM.rightOp ⋙ (I ⋙ DG).op ⋙ VC ≅ VM.rightOp ⋙ (DM ⋙ I').op ⋙ VC :=
    (Functor.isoWhiskerRight a (DG.op ⋙ VC)).symm ≪≫ K ≪≫
      Functor.isoWhiskerLeft (VM.rightOp ⋙ DM.op) dI'.symm
  let eC := antiEquivalenceOfBidual VC ηC
  let L : (I ⋙ DG).op ⋙ VC ≅ (DM ⋙ I').op ⋙ VC :=
    isoOfEquivalenceCompIso (antiEquivalenceOfBidual VM ηM) K'
  (NatIso.removeOp ((eC.fullyFaithfulInverse.whiskeringRight _).preimageIso L)).symm

/-- The self-adjoint case on full subcategories `PC` of `C` and `PM` of `M` that all the
functors preserve. The adjunctions `R ⊣ I`, `R' ⊣ I'` and the isomorphism of left adjoints
are given on the whole categories; the dualities `VC`, `VM`, their bidual isomorphisms,
the self-adjunctions and the commutation of `I`, `I'` with the dualities are given on
`PC` and `PM`. The result is an isomorphism `I ⋙ DG ≅ DM ⋙ I'` on `PM`. -/
def inductionIsoOfSelfAdjointOn (PC : ObjectProperty C) (PM : ObjectProperty M)
    (DG : C ⥤ C) (DM : M ⥤ M) {R R' : C ⥤ M} {I I' : M ⥤ C}
    (adj : R ⊣ I) (adj' : R' ⊣ I')
    (hR : ∀ X, PC X → PM (R.obj X)) (hR' : ∀ X, PC X → PM (R'.obj X))
    (hI : ∀ Y, PM Y → PC (I.obj Y)) (hI' : ∀ Y, PM Y → PC (I'.obj Y))
    (hDG : ∀ X, PC X → PC (DG.obj X)) (hDM : ∀ Y, PM Y → PM (DM.obj Y))
    (VC : PC.FullSubcategoryᵒᵖ ⥤ PC.FullSubcategory)
    (VM : PM.FullSubcategoryᵒᵖ ⥤ PM.FullSubcategory)
    (ηC : 𝟭 _ ≅ VC.rightOp ⋙ VC) (ηM : 𝟭 _ ≅ VM.rightOp ⋙ VM)
    (sG : ((PC.lift (PC.ι ⋙ DG) (fun X => hDG _ X.2)).op ⋙ VC).rightOp ⊣
      (PC.lift (PC.ι ⋙ DG) (fun X => hDG _ X.2)).op ⋙ VC)
    (sM : ((PM.lift (PM.ι ⋙ DM) (fun Y => hDM _ Y.2)).op ⋙ VM).rightOp ⊣
      (PM.lift (PM.ι ⋙ DM) (fun Y => hDM _ Y.2)).op ⋙ VM)
    (J : PC.ι ⋙ DG ⋙ R ≅ PC.ι ⋙ R' ⋙ DM)
    (dI : (PC.lift (PM.ι ⋙ I) (fun Y => hI _ Y.2)).op ⋙ VC ⋙ PC.ι ≅ VM ⋙ PM.ι ⋙ I)
    (dI' : (PC.lift (PM.ι ⋙ I') (fun Y => hI' _ Y.2)).op ⋙ VC ⋙ PC.ι ≅ VM ⋙ PM.ι ⋙ I') :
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
  let Jl : DGl ⋙ Rl ≅ R'l ⋙ DMl := isoOfCompιIso PM J
  let dIl : Il.op ⋙ VC ≅ VM ⋙ Il := isoOfCompιIso PC dI
  let dI'l : I'l.op ⋙ VC ≅ VM ⋙ I'l := isoOfCompιIso PC dI'
  Functor.isoWhiskerRight
    (inductionIsoOfSelfAdjoint VC VM ηC ηM sG sM adjl adj'l Jl dIl dI'l) PC.ι

end Langlands.Endoscopy.CoTempered
