import Langlands.AlgebraicGeometry.NormalizationModuli.SubschemeSheaf
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationZariski

/-! # A parameter for flat closed subschemes over a general base -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FiniteFlatSubschemeParameter

variable {S B : Scheme.{u}} (X : Over S)

private lemma flat_fp_iso {U V T : Scheme.{u}} (p : U ⟶ T) (q : V ⟶ T) (a : U ⟶ V) [IsIso a]
    (h : a ≫ q = p) (I : V.IdealSheafData) (hf : Flat (I.subschemeι ≫ q))
    (hp : LocallyOfFinitePresentation (I.subschemeι ≫ q)) :
    Flat ((I.comap a).subschemeι ≫ p) ∧ LocallyOfFinitePresentation ((I.comap a).subschemeι ≫ p) := by
  have H : IsPullback a p q (𝟙 T) := .of_horiz_isIso ⟨by rw [h, Category.comp_id]⟩
  have sq := (HilbertSchemeUniversalFamily.isPullback_comap a I).flip.paste_vert H
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) sq hf,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq hp⟩

/-- The identification of families after changing base and composing the test. -/
def flatSubschemesEquiv (b : B ⟶ S) (T : Over B) :
    FlatSubschemes X ((Over.map b).obj T) ≃ FlatSubschemes ((Over.pullback b).obj X) T where
  toFun I := ⟨I.1.comap (pullbackLeftPullbackSndIso X.hom b T.hom).hom,
    flat_fp_iso _ _ _ (pullbackLeftPullbackSndIso_hom_snd _ _ _) _ I.2.1 I.2.2⟩
  invFun I := ⟨I.1.comap (pullbackLeftPullbackSndIso X.hom b T.hom).inv,
    flat_fp_iso _ _ _ (pullbackLeftPullbackSndIso_inv_snd_snd _ _ _) _ I.2.1 I.2.2⟩
  left_inv I := by
    apply Subtype.ext
    change (I.1.comap (pullbackLeftPullbackSndIso X.hom b T.hom).hom).comap
      (pullbackLeftPullbackSndIso X.hom b T.hom).inv = I.1
    rw [← comap_comp, Iso.inv_hom_id, comap_id]
  right_inv I := by
    apply Subtype.ext
    change (I.1.comap (pullbackLeftPullbackSndIso X.hom b T.hom).inv).comap
      (pullbackLeftPullbackSndIso X.hom b T.hom).hom = I.1
    rw [← comap_comp, Iso.hom_inv_id, comap_id]

lemma testMap_baseChange (b : B ⟶ S) {U T : Over B} (g : U ⟶ T) :
    (pullbackLeftPullbackSndIso X.hom b U.hom).hom ≫ testMap X ((Over.map b).map g) =
      testMap ((Over.pullback b).obj X) g ≫ (pullbackLeftPullbackSndIso X.hom b T.hom).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, testMap_fst, Category.assoc]
    change (pullbackLeftPullbackSndIso X.hom b U.hom).hom ≫ pullback.fst X.hom (U.hom ≫ b) =
      testMap ((Over.pullback b).obj X) g ≫ (pullbackLeftPullbackSndIso X.hom b T.hom).hom ≫
        pullback.fst X.hom (T.hom ≫ b)
    rw [pullbackLeftPullbackSndIso_hom_fst, pullbackLeftPullbackSndIso_hom_fst]
    exact (testMap_fst_assoc ((Over.pullback b).obj X) g (pullback.fst X.hom b)).symm
  · rw [Category.assoc, testMap_snd, Category.assoc]
    change (pullbackLeftPullbackSndIso X.hom b U.hom).hom ≫ pullback.snd X.hom (U.hom ≫ b) ≫ g.left =
      testMap ((Over.pullback b).obj X) g ≫ (pullbackLeftPullbackSndIso X.hom b T.hom).hom ≫
        pullback.snd X.hom (T.hom ≫ b)
    rw [pullbackLeftPullbackSndIso_hom_snd_assoc, pullbackLeftPullbackSndIso_hom_snd]
    exact (testMap_snd ((Over.pullback b).obj X) g).symm

/-- Restriction of the functor to a new base. -/
def subschemeBaseChangeIso (b : B ⟶ S) :
    (Over.map b).op ⋙ subschemeFunctor X ≅ subschemeFunctor ((Over.pullback b).obj X) :=
  NatIso.ofComponents (fun T => (flatSubschemesEquiv X b T.unop).toIso) (by
    intro T U g
    apply ConcreteCategory.hom_ext
    intro I
    apply Subtype.ext
    change (I.1.comap (testMap X ((Over.map b).map g.unop))).comap
      (pullbackLeftPullbackSndIso X.hom b U.unop.hom).hom =
      (I.1.comap (pullbackLeftPullbackSndIso X.hom b T.unop.hom).hom).comap
        (testMap ((Over.pullback b).obj X) g.unop)
    rw [← comap_comp, ← comap_comp, testMap_baseChange])

def parameterPoint (D : Parameter X) : FlatSubschemes X D.base :=
  ⟨D.ideal, D.flat, D.finitelyPresented⟩

lemma parameterPoint_bijective (D : Parameter X) (T : Over S) :
    Function.Bijective (fun g : T ⟶ D.base => FlatSubschemes.restrict X g (parameterPoint X D)) := by
  rw [Function.bijective_iff_existsUnique]
  intro I
  obtain ⟨g, hg, hu⟩ := D.classifies T I.1 I.2.1 I.2.2
  exact ⟨g, Subtype.ext hg, fun k hk => hu k (congrArg Subtype.val hk)⟩

/-- A classifying ideal gives a representation of the sheaf of closed families. -/
def parameterIso (D : Parameter X) : yoneda.obj D.base ≅ subschemeFunctor X :=
  NatIso.ofComponents (fun T => (Equiv.ofBijective _ (parameterPoint_bijective X D T.unop)).toIso) (by
    intro T U g
    apply ConcreteCategory.hom_ext
    intro k
    apply Subtype.ext
    exact D.eval_comp X g.unop k)

/-- Recover a universal ideal from a representation by evaluating at the identity. -/
def parameterOfIso (P : Over S) (hsep : IsSeparated P.hom) (hfp : LocallyOfFinitePresentation P.hom)
    (e : yoneda.obj P ≅ subschemeFunctor X) : Parameter X := by
  let I : FlatSubschemes X P := e.hom.app (op P) (𝟙 P)
  refine ⟨P, hsep, hfp, I.1, I.2.1, I.2.2, ?_⟩
  intro T J hf hp
  let K : FlatSubschemes X T := ⟨J, hf, hp⟩
  have H (g : T ⟶ P) : e.hom.app (op T) g = FlatSubschemes.restrict X g I := by
    have h := e.hom.naturality_apply g.op (𝟙 P)
    change e.hom.app (op T) (g ≫ 𝟙 P) = FlatSubschemes.restrict X g I at h
    rwa [Category.comp_id] at h
  let k : T ⟶ P := e.inv.app (op T) K
  have hk : e.hom.app (op T) k = K := (e.app (op T)).toEquiv.apply_symm_apply K
  refine ⟨k, congrArg Subtype.val ((H k).symm.trans hk), fun g hg => ?_⟩
  exact (e.app (op T)).toEquiv.injective ((H g).trans ((Subtype.ext hg).trans hk.symm))

open AlgebraicSpace (schemeYoneda)

/-- Glue actual parameters on a cover of the base. -/
theorem parameter_of_openCover (𝒰 : S.OpenCover.{u})
    (D : ∀ i, Parameter ((Over.pullback (𝒰.f i)).obj X)) : Nonempty (Parameter X) := by
  let H (i : 𝒰.I₀) := (D i).base
  let F := subschemeFunctor X ⋙ uliftFunctor.{u + 1}
  have hF : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F :=
    (isSheaf_iff_isSheaf_of_type _ _).mpr (Presieve.isSheaf_comp_uliftFunctor _
      ((isSheaf_iff_isSheaf_of_type _ _).mp (subschemeFunctor_isSheaf X)))
  let e (i : 𝒰.I₀) : (schemeYoneda (𝒰.X i)).obj (H i) ≅ (Over.map (𝒰.f i)).op ⋙ F :=
    Functor.isoWhiskerRight (parameterIso _ (D i) ≪≫ (subschemeBaseChangeIso X (𝒰.f i)).symm)
      uliftFunctor.{u + 1} ≪≫ Functor.associator _ _ _
  obtain ⟨P, ⟨ep⟩⟩ := AlgebraicSpace.LocalRepresentation.exists_representation_zariski hF 𝒰 H e
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  exact ⟨parameterOfIso X P
    (AlgebraicSpace.LocalRepresentation.property_of_local_representations
      (@IsSeparated) P ep 𝒰 H e (fun i => (D i).separated))
    (AlgebraicSpace.LocalRepresentation.property_of_local_representations
      (@LocallyOfFinitePresentation) P ep 𝒰 H e (fun i => (D i).locallyOfFinitePresentation))
    ((fullyFaithfulULiftFunctor.whiskeringRight (Over S)ᵒᵖ).preimageIso ep)⟩

/-- The finite flat subscheme parameter over an arbitrary base. -/
theorem exists_parameter [IsFinite X.hom] [Flat X.hom] [LocallyOfFinitePresentation X.hom] :
    Nonempty (Parameter X) := by
  let 𝒰 := S.affineOpenCover
  apply parameter_of_openCover X 𝒰.openCover
  intro i
  let U : Over (Spec (𝒰.X i)) := (Over.pullback (𝒰.f i)).obj X
  have hf : IsFinite U.hom := inferInstanceAs (IsFinite (pullback.snd X.hom (𝒰.f i)))
  have ht : Flat U.hom := inferInstanceAs (Flat (pullback.snd X.hom (𝒰.f i)))
  have hp : LocallyOfFinitePresentation U.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd X.hom (𝒰.f i)))
  exact Classical.choice (finiteFlatSubschemeParameter _ U hf ht hp)

end Langlands.AlgebraicGeometry.NormalizationModuli
