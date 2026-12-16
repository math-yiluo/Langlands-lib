import Langlands.GroupScheme.Lie.RelativeVectorBaseChange

/-! # Equivariant base change of the relative Lie scheme -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

/-- Taking the adjoint of a point of the pulled-back action evaluates the
original action on the two adjoint points. -/
lemma pullAction_apply {S T : Scheme.{u}} (b : T ⟶ S) {G : GroupScheme S} {X : Over S}
    (a : SchemeAction G X) {Z : Over T}
    (g : Z ⟶ ((baseChange b).obj G).X) (x : Z ⟶ (Over.pullback b).obj X) :
    ((Over.mapPullbackAdj b).homEquiv Z X).symm ((pullAction b a).act g x) =
      a.act (baseChangePointsEquiv b G Z g) (((Over.mapPullbackAdj b).homEquiv Z X).symm x) := by
  let F := Over.pullback b
  change Z ⟶ F.obj G.X at g
  let A := Over.mapPullbackAdj b
  change (A.homEquiv Z X).symm (lift g x ≫ Functor.LaxMonoidal.μ F G.X X ≫ F.map a.hom) =
    lift ((A.homEquiv Z G.X).symm g) ((A.homEquiv Z X).symm x) ≫ a.hom
  rw [← Category.assoc, A.homEquiv_naturality_right_symm]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, ← A.homEquiv_naturality_right_symm, Category.assoc,
      Functor.Monoidal.μ_fst, lift_fst]
  · rw [lift_snd, ← A.homEquiv_naturality_right_symm, Category.assoc,
      Functor.Monoidal.μ_snd, lift_snd]

namespace RelativeVector

variable {S U Z : Scheme.{u}} {G H : GroupScheme S}

private lemma points_ext (V : RelativeVector G) {T : Over S} {x y : T ⟶ V.X}
    (h : (V.points T x).val = (V.points T y).val) : x = y :=
  (V.points T).injective (Subtype.ext h)

/-- Apply a group morphism to the universal infinitesimal point. -/
private def induced (i : G ⟶ H) (V : RelativeVector G) (W : RelativeVector H) : V.X ⟶ W.X :=
  (W.points V.X).symm ⟨(V.points V.X (𝟙 _)).val ≫ i.hom.hom, by
    rw [← Category.assoc, (V.points V.X (𝟙 _)).property, MonObj.one_comp]⟩

private lemma induced_spec (i : G ⟶ H) (V : RelativeVector G) (W : RelativeVector H)
    {T : Over S} (x : T ⟶ V.X) :
    (W.points T (x ≫ induced i V W)).val = (V.points T x).val ≫ i.hom.hom := by
  rw [W.naturality, induced, Equiv.apply_symm_apply]
  rw [← Category.assoc, ← V.naturality, Category.comp_id]

private lemma induced_inverse (i : G ≅ H) (V : RelativeVector G) (W : RelativeVector H) :
    induced i.hom V W ≫ induced i.inv W V = 𝟙 V.X := by
  apply V.points_ext
  have h := induced_spec i.hom V W (𝟙 V.X)
  rw [Category.id_comp] at h
  rw [induced_spec, h, Category.assoc, ← Grp.comp_hom_hom, i.hom_inv_id]
  exact Category.comp_id _

private lemma group_comparison (i : G ≅ H) (V : RelativeVector G) (W : RelativeVector H) :
    ∃ e : V.X ≅ W.X, IsRelativeVectorIso i V W e ∧
      (∀ e', IsRelativeVectorIso i V W e' → e' = e) ∧
      ∀ (T : Over S) (g : T ⟶ G.X) (x : T ⟶ V.X),
        V.adjointAction.act g x ≫ e.hom = W.adjointAction.act (g ≫ i.hom.hom.hom) (x ≫ e.hom) := by
  let e : V.X ≅ W.X := ⟨induced i.hom V W, induced i.inv W V,
    induced_inverse i V W, induced_inverse i.symm W V⟩
  have he : IsRelativeVectorIso i V W e := fun _ x => induced_spec i.hom V W x
  refine ⟨e, he, ?_, ?_⟩
  · intro e' he'
    apply Iso.ext
    apply W.points_ext
    simpa only [Category.id_comp] using (he' _ (𝟙 _)).trans (he _ (𝟙 _)).symm
  · intro T g x
    apply W.points_ext
    rw [he, V.adjoint_spec, W.adjoint_spec, he, MonObj.mul_comp, MonObj.mul_comp,
      GrpObj.inv_comp, Category.assoc]

variable (b : U ⟶ S)

/-- Projection on group points on the split thickening is multiplicative.
The change of parentheses in the structure morphism is the identity on schemes. -/
private def thickPoints (G : GroupScheme S) (T : Over U) :
    (infinitesimal T ⟶ ((baseChange b).obj G).X) ≃*
      (infinitesimal ((Over.map b).obj T) ⟶ G.X) := by
  let j : infinitesimal ((Over.map b).obj T) ≅ (Over.map b).obj (infinitesimal T) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (prod.fst ≫ T.hom) ≫ b = prod.fst ≫ T.hom ≫ b
      rw [Category.id_comp, Category.assoc])
  refine (baseChangePointsEquiv b G (infinitesimal T)).trans ?_
  exact {
    toFun := fun x => j.hom ≫ x
    invFun := fun x => j.inv ≫ x
    left_inv := fun x => j.inv_hom_id_assoc x
    right_inv := fun x => j.hom_inv_id_assoc x
    map_mul' := fun x y => MonObj.comp_mul _ _ _ }

private lemma thickPoints_left (T : Over U) (x : infinitesimal T ⟶ ((baseChange b).obj G).X) :
    (thickPoints b G T x).left = x.left ≫ pullback.fst G.X.hom b :=
  Category.id_comp _

private lemma thickPoints_proj (T : Over U) (g : T ⟶ ((baseChange b).obj G).X) :
    thickPoints b G T (infinitesimalProj T ≫ g) =
      infinitesimalProj ((Over.map b).obj T) ≫ baseChangePointsEquiv b G T g := by
  apply Over.OverMorphism.ext
  rw [thickPoints_left]
  exact Category.assoc (infinitesimalProj T).left g.left _

private lemma thickPoints_zero (T : Over U) (x : infinitesimal T ⟶ ((baseChange b).obj G).X) :
    infinitesimalZero T ≫ x = 1 ↔
      infinitesimalZero ((Over.map b).obj T) ≫ thickPoints b G T x = 1 := by
  rw [← (baseChangePointsEquiv b G T).injective.eq_iff, map_one]
  have hz : baseChangePointsEquiv b G T (infinitesimalZero T ≫ x) =
      infinitesimalZero ((Over.map b).obj T) ≫ thickPoints b G T x := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left, Over.comp_left, Over.comp_left, thickPoints_left]
    exact Category.assoc (infinitesimalZero T).left x.left _
  rw [hz]

private def pulledPoints (V : RelativeVector G) (T : Over U) :
    (T ⟶ (Over.pullback b).obj V.X) ≃ relativeKernel ((baseChange b).obj G) T :=
  ((Over.mapPullbackAdj b).homEquiv T V.X).symm.trans <|
    (V.points _).trans (Equiv.subtypeEquiv (thickPoints b G T).toEquiv
      (thickPoints_zero b (G := G) T)).symm

private lemma pulledPoints_spec (V : RelativeVector G) {T : Over U}
    (x : T ⟶ (Over.pullback b).obj V.X) :
    thickPoints b G T (pulledPoints b V T x).val =
      (V.points _ (((Over.mapPullbackAdj b).homEquiv T V.X).symm x)).val :=
  (thickPoints b G T).apply_symm_apply _

private lemma pulledPoints_natural (V : RelativeVector G) {T T' : Over U}
    (f : T ⟶ T') (x : T' ⟶ (Over.pullback b).obj V.X) :
    (pulledPoints b V T (f ≫ x)).val = infinitesimalMap f ≫ (pulledPoints b V T' x).val := by
  apply (thickPoints b G T).injective
  rw [pulledPoints_spec, Adjunction.homEquiv_naturality_left_symm, V.naturality,
    ← pulledPoints_spec]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, thickPoints_left, thickPoints_left]
  exact (Category.assoc (infinitesimalMap f).left (pulledPoints b V T' x).val.left _).symm

private lemma pulledPoints_action (V : RelativeVector G) {T : Over U}
    (g : T ⟶ ((baseChange b).obj G).X) (x : T ⟶ (Over.pullback b).obj V.X) :
    (pulledPoints b V T ((pullAction b V.adjointAction).act g x)).val =
      (infinitesimalProj T ≫ g) * (pulledPoints b V T x).val * (infinitesimalProj T ≫ g)⁻¹ := by
  apply (thickPoints b G T).injective
  rw [pulledPoints_spec, pullAction_apply, V.adjoint_spec, map_mul, map_mul, map_inv,
    thickPoints_proj, pulledPoints_spec]

set_option backward.isDefEq.respectTransparency.types false in
/-- Use the actual monoidal pullback action on the pullback representative. -/
private def pulled (V : RelativeVector G) : RelativeVector ((baseChange b).obj G) where
  X := (Over.pullback b).obj V.X
  affine := by
    change IsAffineHom (pullback.snd V.X.hom b)
    exact MorphismProperty.pullback_snd (P := @IsAffineHom) V.X.hom b V.affine
  points := pulledPoints b V
  naturality := pulledPoints_natural b V
  adjointAction := pullAction b V.adjointAction
  adjoint_spec := pulledPoints_action b V

private lemma comparison_iff (V : RelativeVector G)
    (W : RelativeVector ((baseChange b).obj G))
    (e : W.X ≅ (Over.pullback b).obj V.X) :
    IsRelativeVectorBaseChange b V W e ↔
      IsRelativeVectorIso (Iso.refl _) W (pulled b V) e := by
  unfold IsRelativeVectorBaseChange IsRelativeVectorIso
  apply forall_congr'
  intro T
  apply forall_congr'
  intro x
  change _ ↔ (pulledPoints b V T (x ≫ e.hom)).val = (W.points T x).val ≫ 𝟙 _
  rw [Category.comp_id, ← (thickPoints b G T).injective.eq_iff, pulledPoints_spec,
    ← thickPoints_left]
  exact ⟨Over.OverMorphism.ext, fun h => congrArg (fun f => f.left) h⟩

private lemma base_comparison (V : RelativeVector G) :
    Nonempty (RelativeVector ((baseChange b).obj G)) ∧
    ∀ W : RelativeVector ((baseChange b).obj G), ∃ e : W.X ≅ (Over.pullback b).obj V.X,
      IsRelativeVectorBaseChange b V W e ∧
      (∀ e', IsRelativeVectorBaseChange b V W e' → e' = e) ∧
      PullEquivariant b V.adjointAction W.adjointAction e := by
  refine ⟨⟨pulled b V⟩, ?_⟩
  intro W
  obtain ⟨e, he, hu, ha⟩ := group_comparison (Iso.refl _) W (pulled b V)
  refine ⟨e, (comparison_iff b V W e).mpr he,
    fun e' h => hu e' ((comparison_iff b V W e').mp h), ?_⟩
  intro T g x
  have h := ha T g x
  change _ = (pullAction b V.adjointAction).act (g ≫ 𝟙 _) (x ≫ e.hom) at h
  rwa [Category.comp_id] at h

private lemma project_id {X T : Over S} (x : T ⟶ (Over.pullback (𝟙 S)).obj X) :
    x ≫ (Over.pullbackId.app X).hom = (Over.mapId S).inv.app T ≫
      ((Over.mapPullbackAdj (𝟙 S)).homEquiv T X).symm x := by
  apply Over.OverMorphism.ext
  change x.left ≫ (Over.pullbackId.hom.app X).left =
    ((Over.mapId S).inv.app T).left ≫ x.left ≫ pullback.fst X.hom (𝟙 S)
  simp [Over.pullbackId, conjugateIsoEquiv]

private lemma project_comp (c : Z ⟶ U) {X : Over S} {T : Over Z}
    (x : T ⟶ (Over.pullback c).obj ((Over.pullback b).obj X)) :
    ((Over.mapPullbackAdj (c ≫ b)).homEquiv T X).symm
        (x ≫ ((Over.pullbackComp c b).app X).inv) =
      (Over.mapComp c b).hom.app T ≫ ((Over.mapPullbackAdj b).homEquiv _ X).symm
        (((Over.mapPullbackAdj c).homEquiv T _).symm x) := by
  apply Over.OverMorphism.ext
  change (x.left ≫ ((Over.pullbackComp c b).inv.app X).left) ≫ pullback.fst X.hom (c ≫ b) =
    ((Over.mapComp c b).hom.app T).left ≫
      (x.left ≫ pullback.fst (pullback.snd X.hom b) c) ≫ pullback.fst X.hom b
  simp [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp_counit_app]

private lemma identity_coherence (V : RelativeVector G)
    (W : RelativeVector ((baseChange (𝟙 S)).obj G))
    (e : W.X ≅ (Over.pullback (𝟙 S)).obj V.X) (d : W.X ≅ V.X)
    (he : IsRelativeVectorBaseChange (𝟙 S) V W e)
    (hd : IsRelativeVectorIso (baseChangeIdIso G) W V d) :
    e ≪≫ Over.pullbackId.app V.X = d := by
  apply Iso.ext
  change e.hom ≫ (Over.pullbackId.app V.X).hom = d.hom
  have h₁ := he W.X (𝟙 _)
  have h₂ := hd W.X (𝟙 _)
  rw [Category.id_comp] at h₁ h₂
  apply V.points_ext
  rw [project_id, V.naturality, h₂]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, h₁, baseChangeIdIso_hom_left]
  change prod.map (𝟙 W.X.left) (𝟙 dualSpec) ≫ _ = _
  rw [prod.map_id_id]
  exact Category.id_comp _

private lemma composition_coherence (c : Z ⟶ U)
    (V : RelativeVector G) (W : RelativeVector ((baseChange b).obj G))
    (D : RelativeVector ((baseChange (c ≫ b)).obj G))
    (I : RelativeVector ((baseChange c).obj ((baseChange b).obj G)))
    (e : W.X ≅ (Over.pullback b).obj V.X) (f : I.X ≅ (Over.pullback c).obj W.X)
    (h : D.X ≅ (Over.pullback (c ≫ b)).obj V.X) (d : D.X ≅ I.X)
    (he : IsRelativeVectorBaseChange b V W e) (hf : IsRelativeVectorBaseChange c W I f)
    (hh : IsRelativeVectorBaseChange (c ≫ b) V D h)
    (hd : IsRelativeVectorIso (baseChangeCompIso b c G) D I d) :
    h ≪≫ (Over.pullbackComp c b).app V.X = d ≪≫ f ≪≫ (Over.pullback c).mapIso e := by
  have h₁ := hh D.X (𝟙 _)
  have h₂ := hd D.X (𝟙 _)
  rw [Category.id_comp] at h₁ h₂
  have hi : (I.points D.X d.hom).val ≫ (baseChangeCompIso b c G).inv.hom.hom =
      (D.points D.X (𝟙 _)).val := by
    rw [h₂, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id]
    exact Category.comp_id _
  apply Iso.ext
  change h.hom ≫ ((Over.pullbackComp c b).app V.X).hom =
    d.hom ≫ f.hom ≫ (Over.pullback c).map e.hom
  apply ((Over.pullbackComp c b).app V.X).eq_comp_inv.mp
  apply ((Over.mapPullbackAdj (c ≫ b)).homEquiv D.X V.X).symm.injective
  rw [project_comp, ← Category.assoc d.hom, Adjunction.homEquiv_naturality_right_symm]
  apply V.points_ext
  rw [V.naturality]
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change _ = prod.map (𝟙 D.X.left) (𝟙 dualSpec) ≫ _
  rw [prod.map_id_id]
  refine h₁.trans (Eq.trans ?_ (Category.id_comp _).symm)
  have hh' := he ((Over.map c).obj D.X)
    (((Over.mapPullbackAdj c).homEquiv D.X W.X).symm (d.hom ≫ f.hom))
  refine Eq.trans ?_ hh'.symm
  rw [hf, ← hi, Over.comp_left]
  exact (Category.assoc _ _ _).trans ((congrArg
    (fun k => (I.points D.X d.hom).val.left ≫ k) (baseChangeCompIso_inv_fst b c G)).trans
      (Category.assoc _ _ _).symm)

end RelativeVector

/-- The relative Lie scheme comparisons are unique, equivariant and coherent. -/
theorem relativeVectorBaseChange : RelativeVectorBaseChangeStatement.{u} :=
  ⟨fun i V W => RelativeVector.group_comparison i V W,
    fun b V => RelativeVector.base_comparison b V,
    fun V W => RelativeVector.identity_coherence V W,
    fun b c => RelativeVector.composition_coherence b c⟩

end Langlands.GroupScheme.Lie
