import Langlands.Geometry.Perverse.OpenHeart
import Langlands.Geometry.Perverse.OpenRestrictionProof
import Langlands.Geometry.Perverse.MiddleTruncationProof
import Langlands.Geometry.Perverse.SeparatedDirectImageProof
import WeilConjectures.CategoryTheory.Triangulated.TStructure.Homology

/-! # Fully faithful perverse adjoints to open restriction -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section Adjoints

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : Triangulated.TStructure C)

private theorem etaBijective (K T : C) [t.IsLE K 0] [t.IsGE T 0] :
    Function.Bijective (fun g : (t.homology₀.obj K).obj ⟶ T ↦ t.homology₀η K ≫ g) := by
  constructor
  · intro f g h
    apply t.from_truncGE_obj_ext
    apply (cancel_epi (inv ((t.truncLEι 0).app K))).mp
    erw [← Category.assoc, ← Category.assoc]
    exact h
  · intro f
    refine ⟨t.descTruncGE ((t.truncLEι 0).app K ≫ f) 0, ?_⟩
    simp [Triangulated.TStructure.homology₀η]

private theorem epsilonBijective (K T : C) [t.IsGE K 0] [t.IsLE T 0] :
    Function.Bijective (fun g : T ⟶ (t.homology₀.obj K).obj ↦ g ≫ t.homology₀ε K) := by
  constructor
  · intro f g h
    apply (cancel_mono (inv ((t.truncGEπ 0).app ((t.truncLE 0).obj K)))).mp
    apply t.to_truncLE_obj_ext
    erw [Category.assoc, Category.assoc]
    exact h
  · intro f
    refine ⟨t.liftTruncLE f 0 ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj K), ?_⟩
    dsimp only [Triangulated.TStructure.homology₀ε]
    erw [Category.assoc, IsIso.hom_inv_id_assoc, t.liftTruncLE_ι]

variable (P : ObjectProperty D)
  {L R : D ⥤ C} {J : C ⥤ D} (a : L ⊣ J) (b : J ⊣ R)
  (hJ : ∀ B : t.heart.FullSubcategory, P (J.obj B.obj))
  (hL : ∀ A : P.FullSubcategory, t.IsLE (L.obj A.obj) 0)
  (hR : ∀ A : P.FullSubcategory, t.IsGE (R.obj A.obj) 0)

include hJ hR b in
private theorem isoEta (K : C) [t.IsLE K 0] (hK : P (J.obj K)) :
    IsIso (J.map (t.homology₀η K)) := by
  have hv (T : D) (hT : P T) :
      Function.Bijective (fun g : J.obj (t.homology₀.obj K).obj ⟶ T ↦
        J.map (t.homology₀η K) ≫ g) := by
    have : t.IsGE (R.obj T) 0 := hR ⟨T, hT⟩
    exact (b.map_comp_bijective_iff _ T).mpr (etaBijective t K _)
  obtain ⟨g, hg : J.map (t.homology₀η K) ≫ g = 𝟙 _⟩ := (hv _ hK).2 (𝟙 _)
  refine ⟨g, hg, (hv _ (hJ (t.homology₀.obj K))).1 ?_⟩
  simp only [← Category.assoc, hg, Category.id_comp, Category.comp_id]

include hJ hL a in
private theorem isoEpsilon (K : C) [t.IsGE K 0] (hK : P (J.obj K)) :
    IsIso (J.map (t.homology₀ε K)) := by
  have hv (T : D) (hT : P T) :
      Function.Bijective (fun g : T ⟶ J.obj (t.homology₀.obj K).obj ↦
        g ≫ J.map (t.homology₀ε K)) := by
    have : t.IsLE (L.obj T) 0 := hL ⟨T, hT⟩
    exact (a.comp_map_bijective_iff _ T).mpr (epsilonBijective t K _)
  obtain ⟨g, hg : g ≫ J.map (t.homology₀ε K) = 𝟙 _⟩ := (hv _ hK).2 (𝟙 _)
  refine ⟨g, (hv _ (hJ (t.homology₀.obj K))).1 ?_, hg⟩
  simp only [Category.assoc, hg, Category.id_comp, Category.comp_id]

private def underlyingHom (X Y : P.FullSubcategory) : (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) where
  toFun f := f.hom
  invFun f := ObjectProperty.homMk f
  left_inv _ := rfl
  right_inv _ := rfl

include a b hL hR in
/-- Pass two fully faithful adjoints to the heart by zeroth cohomology. -/
theorem heartAdjoints [P.IsClosedUnderIsomorphisms] [IsIso a.unit] [IsIso b.counit] :
    HasFullAdjoints (P.lift (t.heart.ι ⋙ J) hJ) := by
  let F := P.lift (t.heart.ι ⋙ J) hJ
  let l (A : P.FullSubcategory) := t.homology₀.obj (L.obj A.obj)
  let r (A : P.FullSubcategory) := t.homology₀.obj (R.obj A.obj)
  let E (A : P.FullSubcategory) (B : t.heart.FullSubcategory) : (l A ⟶ B) ≃ (A ⟶ F.obj B) :=
    have := hL A
    ((t.homology₀ηEquiv _ B).trans (a.homEquiv _ _)).trans (underlyingHom P A (F.obj B)).symm
  have he (A : P.FullSubcategory) (B B' : t.heart.FullSubcategory) (g : B ⟶ B') (f : l A ⟶ B) :
      E A B' (f ≫ g) = E A B f ≫ F.map g := by
    have := hL A
    apply ObjectProperty.hom_ext
    change a.homEquiv _ _ (t.homology₀η _ ≫ (f.hom ≫ g.hom)) =
      a.homEquiv _ _ (t.homology₀η _ ≫ f.hom) ≫ J.map g.hom
    rw [← Category.assoc, a.homEquiv_naturality_right]
  let E' (B : t.heart.FullSubcategory) (A : P.FullSubcategory) : (F.obj B ⟶ A) ≃ (B ⟶ r A) :=
    have := hR A
    ((underlyingHom P (F.obj B) A).trans (b.homEquiv _ _)).trans (t.homology₀εEquiv B _).symm
  have he' (B' B : t.heart.FullSubcategory) (A : P.FullSubcategory) (f : B' ⟶ B)
      (g : F.obj B ⟶ A) : E' B' A (F.map f ≫ g) = f ≫ E' B A g := by
    have := hR A
    obtain ⟨x, rfl⟩ := (E' B A).symm.surjective g
    rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
    apply ObjectProperty.hom_ext
    change J.map f.hom ≫ (b.homEquiv _ _).symm (x.hom ≫ t.homology₀ε _) =
      (b.homEquiv _ _).symm ((f.hom ≫ x.hom) ≫ t.homology₀ε _)
    rw [Category.assoc, b.homEquiv_naturality_left_symm f.hom]
  refine ⟨_, _, Adjunction.adjunctionOfEquivLeft E he,
    Adjunction.adjunctionOfEquivRight E' he', ?_, ?_⟩
  · refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro A
    have := hL A
    have hK : P (J.obj (L.obj A.obj)) := P.prop_of_iso (asIso (a.unit.app A.obj)) A.property
    have := isoEta t P b hJ hR _ hK
    apply (ObjectProperty.isIso_hom_iff _).mp
    change IsIso (a.unit.app A.obj ≫ J.map (t.homology₀η (L.obj A.obj) ≫ 𝟙 _))
    rw [Category.comp_id]
    infer_instance
  · refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro A
    have := hR A
    have hK : P (J.obj (R.obj A.obj)) := P.prop_of_iso (asIso (b.counit.app A.obj)).symm A.property
    have := isoEpsilon t P a hJ hL _ hK
    apply (ObjectProperty.isIso_hom_iff _).mp
    change IsIso (J.map (𝟙 _ ≫ t.homology₀ε (R.obj A.obj)) ≫ b.counit.app A.obj)
    rw [Category.id_comp]
    infer_instance

end Adjoints

attribute [local instance 30000] adicDerived

set_option maxHeartbeats 1000000 in
theorem openHeart : OpenHeartStatement.{u} := by
  intro F _ hF ℓ _ hne X U a _ _ j _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let t := middleTStructure ℓ X (hasMiddleCut F hF ℓ hne X a 0)
  let s := middleTStructure ℓ U (hasMiddleCut F hF ℓ hne U (j ≫ a) 0)
  obtain ⟨h, hi, hL, hJ⟩ := openRestriction F ℓ X U a j
  obtain ⟨h', hR, hi'⟩ := separatedDirectImage F ℓ hne X U a j
  have : IsIso (pullPush ℓ j h').counit := hi' (Or.inl inferInstance)
  have hp : PreservesHeart ℓ j := fun K ↦
    ⟨(hJ K.obj 0).1 K.property.1, (hJ K.obj 0).2 K.property.2⟩
  exact ⟨⟨t.abelianHeartFullSubcategory⟩, ⟨s.abelianHeartFullSubcategory⟩, hp,
    heartAdjoints t s.heart (extendPull ℓ j h) (pullPush ℓ j h') hp
      (fun A ↦ ⟨hL A.obj 0 A.property.1⟩)
      (fun A ↦ ⟨hR inferInstance A.obj 0 A.property.2⟩)⟩

end Langlands.Geometry.Perverse
