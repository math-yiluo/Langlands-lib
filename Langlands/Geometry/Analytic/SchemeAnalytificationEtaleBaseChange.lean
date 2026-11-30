import Langlands.Geometry.Analytic.SchemeAnalytificationEtaleDensity
import Langlands.Geometry.Analytic.EtaleSiteRestrictionCoherence
import Langlands.Geometry.EtaleInverseImageRestriction
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Étale restriction commutes with separated-scheme analytification -/

noncomputable section

universe u a b

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Analytic.SchemeAnalytification

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open SaturatedAtlasPresentation
open Langlands.Sheaf (HasImagePullbacks)

section RestrictionMate

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

private theorem mate_whisker_eq {G G' : C ⥤ E} {H H' : D ⥤ F}
    (α : G ⟶ G') (β : H ⟶ H') (s : TwoSquare G' L₁ L₂ H') (t : TwoSquare G L₁ L₂ H)
    (h : (mateEquiv adj₁ adj₂ s).whiskerRight α =
      (mateEquiv adj₁ adj₂ t).whiskerLeft β) :
    s.whiskerTop α = t.whiskerBottom β := by
  apply NatTrans.ext
  funext c
  apply (adj₂.homEquiv _ _).injective
  have hs := unit_mateEquiv adj₁ adj₂ s c
  have ht := unit_mateEquiv adj₁ adj₂ t c
  simp only [Functor.id_obj] at hs ht
  have hh := congrArg (fun n => n.app (L₁.obj c)) h
  simp only [TwoSquare.whiskerRight_app, TwoSquare.whiskerLeft_app] at hh
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app,
    Adjunction.homEquiv_unit, Functor.map_comp]
  calc
    _ = α.app c ≫ G'.map (adj₁.unit.app c) ≫ (mateEquiv adj₁ adj₂ s).app (L₁.obj c) := by
      rw [adj₂.unit_naturality_assoc, ← hs]
    _ = G.map (adj₁.unit.app c) ≫
        (mateEquiv adj₁ adj₂ t).app (L₁.obj c) ≫ R₂.map (β.app (L₁.obj c)) := by
      rw [← Category.assoc, ← α.naturality, Category.assoc]
      simp only [Functor.comp_obj, hh]
    _ = _ := by rw [← Category.assoc, ht, Category.assoc]

private theorem mate_hId_vId (adj : L₁ ⊣ R₁) :
    mateEquiv adj adj (TwoSquare.hId L₁) = TwoSquare.vId R₁ := by
  apply NatTrans.ext
  funext d
  apply (adj.homEquiv _ _).symm.injective
  have h := mateEquiv_counit adj adj (TwoSquare.hId L₁) d
  simp only [TwoSquare.hId_app, Functor.id_obj, Functor.id_map] at h
  simp only [Adjunction.homEquiv_counit, TwoSquare.vId_app]
  exact h.trans (congrArg (· ≫ adj.counit.app d) (L₁.map_id (R₁.obj d)).symm)

end RestrictionMate

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

set_option quotPrecheck false in
local notation "Sep" => (separatedLocallyFiniteTypeOver K).FullSubcategory
local notation "J" => separatedAlgebraicEtaleTopology K
local notation "An" => localizedAnalytification K
set_option quotPrecheck false in
local notation "Jₐ" => fun X : Sep => etaleTopology ((An).obj X)
local notation "Forget" => separatedAlgebraicEtaleForget K

variable {X Y : (separatedLocallyFiniteTypeOver K).FullSubcategory}
  (f : X ⟶ Y)

open Langlands.Shimura.Coefficients (etaleObjectPullback)

private theorem algebraicBaseChangeMap_isPullback {T S : Scheme.{u}} (k : S ⟶ T)
    {U V : T.Etale} (a : V ⟶ U) :
    IsPullback ((etaleObjectPullback k).map a).left (pullback.fst V.hom k)
      (pullback.fst U.hom k) a.left := by
  have hfst : ((etaleObjectPullback k).map a).left ≫ pullback.fst U.hom k =
      pullback.fst V.hom k ≫ a.left := pullback.lift_fst _ _ _
  have hsnd : ((etaleObjectPullback k).map a).left ≫ pullback.snd U.hom k = pullback.snd V.hom k :=
    MorphismProperty.Over.w ((etaleObjectPullback k).map a)
  have h : IsPullback (pullback.snd V.hom k) (pullback.fst V.hom k) k (a.left ≫ U.hom) :=
    (MorphismProperty.Over.w a).symm ▸ (IsPullback.of_hasPullback V.hom k).flip
  rw [← hsnd] at h
  exact h.of_right hfst (IsPullback.of_hasPullback U.hom k).flip

private abbrev ordinaryBaseChange (U : SeparatedAlgebraicEtale K Y) : X.obj.left.Etale :=
  (etaleObjectPullback f.hom.left).obj ((Forget Y).obj U)

private abbrev ordinaryBaseChangeMap {U V : SeparatedAlgebraicEtale K Y} (g : U ⟶ V) :
    ordinaryBaseChange K f U ⟶ ordinaryBaseChange K f V :=
  (etaleObjectPullback f.hom.left).map ((Forget Y).map g)

private def baseChangeObj (U : SeparatedAlgebraicEtale K Y) : SeparatedAlgebraicEtale K X := by
  let t := ordinaryBaseChange K f U
  let : Etale t.hom := t.prop
  let : IsSeparated U.left.obj.hom := U.left.property.2
  let : IsSeparated (U.hom.hom.left ≫ Y.obj.hom) :=
    (Over.w U.hom.hom).symm ▸ (show IsSeparated U.left.obj.hom from inferInstance)
  let : IsSeparated U.hom.hom.left := IsSeparated.of_comp U.hom.hom.left Y.obj.hom
  let : IsSeparated t.hom :=
    IsSeparated.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
      (show IsSeparated U.hom.hom.left from inferInstance)
  let : LocallyOfFiniteType X.obj.hom := X.property.1
  let : IsSeparated X.obj.hom := X.property.2
  let s := t.hom ≫ X.obj.hom
  let T : Sep := ⟨Over.mk s, inferInstanceAs (LocallyOfFiniteType s), inferInstanceAs (IsSeparated s)⟩
  let p : T ⟶ X := ObjectProperty.homMk (Over.homMk t.hom rfl)
  exact MorphismProperty.Over.mk ⊤ p t.prop

/-- Base change of separated algebraic étale objects by the actual scheme pullback. -/
def separatedEtaleBaseChange : SeparatedAlgebraicEtale K Y ⥤ SeparatedAlgebraicEtale K X where
  obj := baseChangeObj K f
  map {U V} g := by
    let a := ordinaryBaseChangeMap K f g
    have ha := MorphismProperty.Over.w a
    let m : (baseChangeObj K f U).left ⟶ (baseChangeObj K f V).left :=
      ObjectProperty.homMk (Over.homMk a.left (by
        change a.left ≫ (ordinaryBaseChange K f V).hom ≫ X.obj.hom =
          (ordinaryBaseChange K f U).hom ≫ X.obj.hom
        rw [← Category.assoc, ha]))
    exact MorphismProperty.Over.homMk m ((separatedLocallyFiniteTypeOver K).ι.map_injective
      (Over.OverMorphism.ext ha))
  map_id U := by
    have h : ordinaryBaseChangeMap K f (𝟙 U) = 𝟙 (ordinaryBaseChange K f U) := by
      unfold ordinaryBaseChangeMap
      exact (congrArg (etaleObjectPullback f.hom.left).map ((Forget Y).map_id U)).trans
        ((etaleObjectPullback f.hom.left).map_id _)
    apply MorphismProperty.Over.Hom.ext
    apply (separatedLocallyFiniteTypeOver K).ι.map_injective
    exact Over.OverMorphism.ext (congrArg (fun z : ordinaryBaseChange K f U ⟶ ordinaryBaseChange K f U => z.left) h)
  map_comp {U V W} g h := by
    have heq : ordinaryBaseChangeMap K f (g ≫ h) =
        ordinaryBaseChangeMap K f g ≫ ordinaryBaseChangeMap K f h := by
      unfold ordinaryBaseChangeMap
      rw [Functor.map_comp, Functor.map_comp]
    apply MorphismProperty.Over.Hom.ext
    apply (separatedLocallyFiniteTypeOver K).ι.map_injective
    exact Over.OverMorphism.ext (congrArg (fun z : ordinaryBaseChange K f U ⟶ ordinaryBaseChange K f W => z.left) heq)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem forget_baseChange_obj (U : SeparatedAlgebraicEtale K Y) :
    ((Forget X).obj ((separatedEtaleBaseChange K f).obj U)) = ordinaryBaseChange K f U := rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem forget_baseChange_map {U V : SeparatedAlgebraicEtale K Y} (g : U ⟶ V) :
    (Forget X).map ((separatedEtaleBaseChange K f).map g) = ordinaryBaseChangeMap K f g := rfl

/-- Forgetting the separated presentation leaves the ordinary scheme base change functor. -/
def separatedEtaleBaseChangeForgetIso :
    separatedEtaleBaseChange K f ⋙ Forget X ≅ Forget Y ⋙ etaleObjectPullback f.hom.left :=
  NatIso.ofComponents (fun U => eqToIso (forget_baseChange_obj K f U)) (fun g => by
    apply MorphismProperty.Over.Hom.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

private abbrev baseChangeProjection (U : SeparatedAlgebraicEtale K Y) :
    ((separatedEtaleBaseChange K f).obj U).left ⟶ U.left :=
  ObjectProperty.homMk (Over.homMk (pullback.fst U.hom.hom.left f.hom.left) (by
    have hw : U.hom.hom.left ≫ Y.obj.hom = U.left.obj.hom := Over.w U.hom.hom
    have hf : f.hom.left ≫ Y.obj.hom = X.obj.hom := Over.w f.hom
    change pullback.fst U.hom.hom.left f.hom.left ≫ U.left.obj.hom =
      pullback.snd U.hom.hom.left f.hom.left ≫ X.obj.hom
    rw [← hw, ← Category.assoc, pullback.condition, Category.assoc, hf]))

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem baseChange_isSchemePullback (U : SeparatedAlgebraicEtale K Y) :
    IsPullback (baseChangeProjection K f U).hom.left
      ((separatedEtaleBaseChange K f).obj U).hom.hom.left U.hom.hom.left f.hom.left :=
  IsPullback.of_hasPullback _ _

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem baseChange_map_projection {U V : SeparatedAlgebraicEtale K Y} (g : U ⟶ V) :
    ((separatedEtaleBaseChange K f).map g).left ≫ baseChangeProjection K f V =
      baseChangeProjection K f U ≫ g.left := by
  apply (separatedLocallyFiniteTypeOver K).ι.map_injective
  apply Over.OverMorphism.ext
  exact (algebraicBaseChangeMap_isPullback f.hom.left ((Forget Y).map g)).w

variable (S : (separatedLocallyFiniteTypeOver K).FullSubcategory)

private abbrev algebraicEtaleUnderlying (S : Sep) :=
  Scheme.Etale.forget S.obj.left ⋙ Over.forget S.obj.left

private abbrev sepEtalePrecoverage (S : Sep) : Precoverage (SeparatedAlgebraicEtale K S) :=
  S.obj.left.smallEtaleTopology.toPrecoverage.comap (Forget S)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem sepEtalePrecoverage_ofArrows_iff {U : SeparatedAlgebraicEtale K S}
    {I : Type*} {V : I → SeparatedAlgebraicEtale K S} {g : ∀ i, V i ⟶ U} :
    Presieve.ofArrows V g ∈ sepEtalePrecoverage K S U ↔
      ∀ x : U.left.obj.left, ∃ i, x ∈ Set.range (g i).left.hom.left := by
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, GrothendieckTopology.mem_toPrecoverage_iff,
    Scheme.ofArrows_mem_smallEtaleTopology_iff]
  change (⋃ i, Set.range (g i).left.hom.left) = Set.univ ↔ _
  rw [Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separatedEtaleBaseChangeCoverPreserving :
    sepEtalePrecoverage K Y ≤ (sepEtalePrecoverage K X).comap (separatedEtaleBaseChange K f) := by
  intro U R hR
  obtain ⟨I, V, g, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, sepEtalePrecoverage_ofArrows_iff]
  have hcover := (sepEtalePrecoverage_ofArrows_iff K Y).mp hR
  intro y
  obtain ⟨i, x, hx⟩ := hcover ((baseChangeProjection K f U).hom.left y)
  have hpb := algebraicBaseChangeMap_isPullback f.hom.left ((Forget Y).map (g i))
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback hpb y x hx.symm
  exact ⟨i, z, hz⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separatedEtaleBaseChangeHasImagePullbacks :
    HasImagePullbacks (separatedEtaleBaseChange K f) := by
  intro W U V g h
  obtain ⟨T, p, q, hpq⟩ := separatedAlgebraicEtale_exists_schemePullback K g h
  have hs : p ≫ g = q ≫ h := MorphismProperty.Over.Hom.ext
    ((separatedLocallyFiniteTypeOver K).ι.map_injective (Over.OverMorphism.ext hpq.w))
  refine ⟨T, p, q, hs, ?_⟩
  apply IsPullback.of_map_of_faithful (F := Forget X)
  have hpb : IsPullback ((Forget Y).map p) ((Forget Y).map q) ((Forget Y).map g) ((Forget Y).map h) :=
    IsPullback.of_map_of_faithful (F := algebraicEtaleUnderlying K Y) hpq
  exact hpb.map (etaleObjectPullback f.hom.left)

/-- Actual base change is continuous for the small separated algebraic étale topologies. -/
instance separatedEtaleBaseChangeContinuous :
    (separatedEtaleBaseChange K f).IsContinuous (J Y) (J X) :=
  (separatedEtaleBaseChangeHasImagePullbacks K f).isContinuous _ _
    (separatedEtaleBaseChangeCoverPreserving K f)

variable (hf : Etale f.hom.left)

local instance : (separatedEtale K).IsMultiplicative := inferInstance

/-- For an étale base morphism, the composite structure map is an object of the target site. -/
abbrev separatedEtalePostcompose : SeparatedAlgebraicEtale K X ⥤ SeparatedAlgebraicEtale K Y :=
  MorphismProperty.Over.map ⊤ (show separatedEtale K f from hf)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separatedEtalePostcomposeHasImagePullbacks :
    HasImagePullbacks (separatedEtalePostcompose K f hf) := by
  intro W U V g h
  obtain ⟨T, p, q, hpq⟩ := separatedAlgebraicEtale_exists_schemePullback K g h
  have hs : p ≫ g = q ≫ h := MorphismProperty.Over.Hom.ext
    ((separatedLocallyFiniteTypeOver K).ι.map_injective (Over.OverMorphism.ext hpq.w))
  refine ⟨T, p, q, hs, ?_⟩
  apply IsPullback.of_map_of_faithful (F := Forget Y ⋙ algebraicEtaleUnderlying K Y)
  exact hpq

/-- Postcomposition along an étale map of bases is continuous on separated algebraic sites. -/
instance separatedEtalePostcomposeContinuous :
    (separatedEtalePostcompose K f hf).IsContinuous (J X) (J Y) := by
  apply (separatedEtalePostcomposeHasImagePullbacks K f hf).isContinuous
  intro U R hR
  obtain ⟨I, V, g, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, sepEtalePrecoverage_ofArrows_iff]
  exact (sepEtalePrecoverage_ofArrows_iff K X).mp hR

private def ordinaryPostcomposeAdj (hf : Etale f.hom.left) :
    MorphismProperty.Over.map ⊤ hf ⊣ etaleObjectPullback f.hom.left := by
  letI : Etale f.hom.left := hf
  exact Langlands.Geometry.EtalePullback.siteMapPullbackAdjunction f.hom.left

set_option maxHeartbeats 350000 in
/-- Postcomposition and base change are adjoint on the separated algebraic sites. -/
def separatedEtalePostcomposeAdj :
    separatedEtalePostcompose K f hf ⊣ separatedEtaleBaseChange K f := by
  let eₓ := separatedAlgebraicEtaleForgetFullyFaithful K X
  let eᵧ := separatedAlgebraicEtaleForgetFullyFaithful K Y
  let adj := ordinaryPostcomposeAdj K f hf
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun U V =>
        (eᵧ.homEquiv (X := (separatedEtalePostcompose K f hf).obj U) (Y := V)).trans
          ((adj.homEquiv ((Forget X).obj U) ((Forget Y).obj V)).trans
            (eₓ.homEquiv (X := U) (Y := (separatedEtaleBaseChange K f).obj V)).symm)
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }
  · intro U' U V g h
    apply eᵧ.map_injective
    change eᵧ.homEquiv _ = eᵧ.homEquiv _
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Functor.FullyFaithful.homEquiv_apply,
      Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage, Functor.map_comp]
    exact adj.homEquiv_naturality_left_symm ((Forget X).map g) ((Forget X).map h)
  · intro U V V' g h
    apply eₓ.map_injective
    change eₓ.homEquiv _ = eₓ.homEquiv _
    simp only [Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Functor.map_comp]
    let eV := eₓ.homEquiv (X := U) (Y := (separatedEtaleBaseChange K f).obj V)
    let eV' := eₓ.homEquiv (X := U) (Y := (separatedEtaleBaseChange K f).obj V')
    let a := adj.homEquiv ((Forget X).obj U) ((Forget Y).obj V) ((Forget Y).map g)
    let a' := adj.homEquiv ((Forget X).obj U) ((Forget Y).obj V')
      ((Forget Y).map g ≫ (Forget Y).map h)
    change eV' (eV'.symm a') = eV (eV.symm a) ≫ (Forget X).map ((separatedEtaleBaseChange K f).map h)
    rw [eV'.apply_symm_apply, eV.apply_symm_apply, forget_baseChange_map]
    change a' = a ≫ (etaleObjectPullback f.hom.left).map ((Forget Y).map h)
    exact adj.homEquiv_naturality_right (X := (Forget X).obj U)
      (Y := (Forget Y).obj V) (Y' := (Forget Y).obj V') ((Forget Y).map g) ((Forget Y).map h)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separatedEtalePostcomposeAdj_counit_left (U : SeparatedAlgebraicEtale K Y) :
    ((separatedEtalePostcomposeAdj K f hf).counit.app U).left =
      baseChangeProjection K f U := by
  apply (separatedLocallyFiniteTypeOver K).ι.map_injective
  apply Over.OverMorphism.ext
  change ((Forget Y).map ((separatedEtalePostcomposeAdj K f hf).counit.app U)).left =
    pullback.fst U.hom.hom.left f.hom.left
  simp only [separatedEtalePostcomposeAdj, Adjunction.mkOfHomEquiv_counit_app,
    Equiv.symm_trans_apply, Equiv.symm_symm, Functor.FullyFaithful.homEquiv_symm_apply,
    Functor.FullyFaithful.map_preimage]
  rfl

variable (hSmall : StrongEtaleSmallIndexComparisonStatement.{u})

/-- Analytification of the separated algebraic base change agrees with analytic base change,
by the actual pullback property of the analytified scheme square. -/
def separatedEtaleAnalytificationBaseChangeIso :
    separatedEtaleBaseChange K f ⋙ separatedEtaleAnalytification K X hSmall ≅
      separatedEtaleAnalytification K Y hSmall ⋙ EtaleSite.baseChange ((An).map f) := by
  let P := separatedEtaleBaseChange K f ⋙ separatedEtaleAnalytification K X hSmall
  let Q := separatedEtaleAnalytification K Y hSmall ⋙ EtaleSite.baseChange ((An).map f)
  let p (U : SeparatedAlgebraicEtale K Y) :=
    localizedAnalytification_map_isPullback K (baseChange_isSchemePullback K f U)
  let q (U : SeparatedAlgebraicEtale K Y) := EtaleSite.baseChange_isPullback ((An).map f)
    ((separatedEtaleAnalytification K Y hSmall).obj U)
  let e (U : SeparatedAlgebraicEtale K Y) : P.obj U ≅ Q.obj U :=
    MorphismProperty.Over.isoMk ((p U).isoIsPullback _ _ (q U))
      ((p U).isoIsPullback_hom_snd _ _ (q U))
  refine NatIso.ofComponents e ?_
  intro U V g
  apply MorphismProperty.Over.Hom.ext
  apply (q V).hom_ext
  · simp only [MorphismProperty.Comma.comp_left, Category.assoc]
    change (P.map g).left ≫ ((p V).isoIsPullback _ _ (q V)).hom ≫ _ =
      ((p U).isoIsPullback _ _ (q U)).hom ≫ (Q.map g).left ≫ _
    rw [(p V).isoIsPullback_hom_fst _ _ (q V)]
    let gₐ := (separatedEtaleAnalytification K Y hSmall).map g
    have hn := EtaleSite.baseChange_map_projection ((An).map f) gₐ
    have hg : (P.map g).left ≫ (An).map (baseChangeProjection K f V) =
        (An).map (baseChangeProjection K f U) ≫ gₐ.left := by
      change (An).map ((separatedEtaleBaseChange K f).map g).left ≫
        (An).map (baseChangeProjection K f V) = (An).map (baseChangeProjection K f U) ≫
        (An).map g.left
      rw [← (An).map_comp, ← (An).map_comp, baseChange_map_projection]
    refine hg.trans ?_
    symm
    refine (congrArg (((p U).isoIsPullback _ _ (q U)).hom ≫ ·) hn).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ gₐ.left) ((p U).isoIsPullback_hom_fst _ _ (q U)))
  · exact (MorphismProperty.Over.w ((P.map g) ≫ (e V).hom)).trans
      (MorphismProperty.Over.w ((e U).hom ≫ Q.map g)).symm

variable (A : Type a) [Category.{b} A]

private abbrev separatedRestriction : Sheaf (J Y) A ⥤ Sheaf (J X) A :=
  (separatedEtalePostcompose K f hf).sheafPushforwardContinuous A (J X) (J Y)

private abbrev separatedDirectImage : Sheaf (J X) A ⥤ Sheaf (J Y) A :=
  (separatedEtaleBaseChange K f).sheafPushforwardContinuous A (J Y) (J X)

include hf hSmall in
/-- Recognize the analytification of an étale map in the separated scheme category. -/
theorem etale_localizedAnalytification_map : etale ((An).map f) := by
  let : LocallyOfFiniteType X.obj.hom := X.property.1
  let : LocallyOfFiniteType Y.obj.hom := Y.property.1
  let : IsSeparated X.obj.hom := X.property.2
  let : IsSeparated Y.obj.hom := Y.property.2
  let : Etale f.hom.left := hf
  exact Localized.etale_map K X.obj.hom Y.obj.hom hSmall f.hom.left (Over.w f.hom)

/-- Analytification commutes with postcomposition of étale tests by functoriality of the
underlying analytification. The components are identities on the analytic sources. -/
def separatedEtaleAnalytificationPostcomposeIso :
    separatedEtaleAnalytification K X hSmall ⋙
        EtaleSite.postcomposeEtale (etale_localizedAnalytification_map K f hf hSmall) ≅
      separatedEtalePostcompose K f hf ⋙ separatedEtaleAnalytification K Y hSmall :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl _)
      ((Category.id_comp _).trans ((An).map_comp U.hom f)))
    (fun _ => MorphismProperty.Over.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm))

private def analyticPostcomposeSiteAdj :
    EtaleSite.postcomposeEtale (etale_localizedAnalytification_map K f hf hSmall) ⊣
      EtaleSite.baseChange ((An).map f) := by
  letI : (etale (K := K)).HasPullbacksAlong ((An).map f) := ⟨fun g hg =>
    (EtaleSite.baseChange_isPullback ((An).map f) (MorphismProperty.Over.mk ⊤ g hg)).hasPullback⟩
  letI : (etale (K := K) :
      MorphismProperty (LocalizedCategory.{u, u, u} (K := K))).IsStableUnderBaseChange :=
    localizedEtaleBaseChange
  exact MorphismProperty.Over.mapPullbackAdj etale ⊤ ((An).map f)
    (etale_localizedAnalytification_map K f hf hSmall) trivial

set_option maxHeartbeats 500000 in
/-- The pullback comparison is the adjunction mate of the postcomposition comparison. -/
theorem separatedEtaleAnalytification_mate :
    mateEquiv (separatedEtalePostcomposeAdj K f hf) (analyticPostcomposeSiteAdj K f hf hSmall)
      (separatedEtaleAnalytificationPostcomposeIso K f hf hSmall).hom =
        (separatedEtaleAnalytificationBaseChangeIso K f hSmall).hom := by
  apply NatTrans.ext
  funext U
  apply MorphismProperty.Over.Hom.ext
  let V := (separatedEtaleAnalytification K Y hSmall).obj U
  let m := mateEquiv (separatedEtalePostcomposeAdj K f hf) (analyticPostcomposeSiteAdj K f hf hSmall)
    (separatedEtaleAnalytificationPostcomposeIso K f hf hSmall).hom
  let e := separatedEtaleAnalytificationBaseChangeIso K f hSmall
  let q := EtaleSite.baseChange_isPullback ((An).map f) V
  change (m.app U).left = (e.hom.app U).left
  apply q.hom_ext
  · have h := congrArg (fun a => a.left)
      (mateEquiv_counit (separatedEtalePostcomposeAdj K f hf)
        (analyticPostcomposeSiteAdj K f hf hSmall)
        (separatedEtaleAnalytificationPostcomposeIso K f hf hSmall).hom U)
    change _ ≫ EtaleSite.baseChangeProjection ((An).map f) V =
      𝟙 _ ≫ (An).map ((separatedEtalePostcomposeAdj K f hf).counit.app U).left at h
    rw [Category.id_comp, separatedEtalePostcomposeAdj_counit_left] at h
    let p := localizedAnalytification_map_isPullback K (baseChange_isSchemePullback K f U)
    exact h.trans (p.isoIsPullback_hom_fst _ _ q).symm
  · exact (MorphismProperty.Over.w (m.app U)).trans (MorphismProperty.Over.w (e.hom.app U)).symm

/-- Restriction on the ordinary analytic étale site along the analytified étale map. -/
abbrev analytifiedEtaleRestriction : Sheaf (Jₐ Y) A ⥤ Sheaf (Jₐ X) A :=
  EtaleSite.restriction A (etale_localizedAnalytification_map K f hf hSmall)

/-- Equality of the scheme maps identifies the corresponding analytic restrictions. -/
def analytifiedEtaleRestrictionCongr {f g : X ⟶ Y}
    (hf : Etale f.hom.left) (hg : Etale g.hom.left) (e : f = g) :
    analytifiedEtaleRestriction K f hf hSmall A ≅ analytifiedEtaleRestriction K g hg hSmall A := by
  subst g
  exact Iso.refl _

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separated_identityEtale (X : Sep) : Etale (𝟙 X : X ⟶ X).hom.left :=
  (separatedEtale K).id_mem X

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separated_compEtale (hf : Etale f.hom.left)
    {Z : Sep} (g : Z ⟶ X) (hg : Etale g.hom.left) : Etale (g ≫ f).hom.left :=
  (separatedEtale K).comp_mem g f hg hf

private def separatedRestrictionId (X : Sep) :
    separatedRestriction K (𝟙 X) (separated_identityEtale K X) A ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId'
    (F'' := separatedEtalePostcompose K (𝟙 X) (separated_identityEtale K X))
    (MorphismProperty.Over.mapId (P := separatedEtale K) ⊤ X) A (J X)

/-- Restriction along the analytified identity is canonically the identity on analytic sheaves. -/
def analytifiedEtaleRestrictionId (X : Sep) :
    analytifiedEtaleRestriction K (𝟙 X) (separated_identityEtale K X) hSmall A ≅ 𝟭 _ :=
  EtaleSite.restrictionId A
    (etale_localizedAnalytification_map K (𝟙 X) (separated_identityEtale K X) hSmall)
    ((An).map_id X)

/-- Transport of the identity comparison along equality of separated scheme arrows
agrees with the comparison for the induced equality of analytic arrows. -/
theorem analytifiedEtaleRestrictionId_of_eq (X : Sep) {i : X ⟶ X}
    (hi : Etale i.hom.left) (e : i = 𝟙 X) :
    analytifiedEtaleRestrictionCongr K hSmall A hi (separated_identityEtale K X) e ≪≫
        analytifiedEtaleRestrictionId K hSmall A X =
      EtaleSite.restrictionId A (etale_localizedAnalytification_map K i hi hSmall)
        ((congrArg (An).map e).trans ((An).map_id X)) := by
  subst i
  change Iso.refl _ ≪≫ analytifiedEtaleRestrictionId K hSmall A X =
    analytifiedEtaleRestrictionId K hSmall A X
  simp

variable {Z : (separatedLocallyFiniteTypeOver K).FullSubcategory}
  (g : Z ⟶ X) (hg : Etale g.hom.left)

private def separatedRestrictionComp :
    separatedRestriction K f hf A ⋙ separatedRestriction K g hg A ≅
      separatedRestriction K (g ≫ f) (separated_compEtale K f hf g hg) A :=
  Functor.sheafPushforwardContinuousComp'
    (F := separatedEtalePostcompose K g hg) (G := separatedEtalePostcompose K f hf)
    (FG := separatedEtalePostcompose K (g ≫ f) (separated_compEtale K f hf g hg))
    (MorphismProperty.Over.mapComp (P := separatedEtale K) ⊤ hg hf).symm A (J Z) (J X) (J Y)

/-- Successive restrictions along analytified étale maps identify with restriction along the
analytification of the composite. -/
def analytifiedEtaleRestrictionComp :
    analytifiedEtaleRestriction K f hf hSmall A ⋙ analytifiedEtaleRestriction K g hg hSmall A ≅
      analytifiedEtaleRestriction K (g ≫ f) (separated_compEtale K f hf g hg) hSmall A :=
  EtaleSite.restrictionComp A
    (etale_localizedAnalytification_map K g hg hSmall)
    (etale_localizedAnalytification_map K f hf hSmall)
    (etale_localizedAnalytification_map K (g ≫ f) (separated_compEtale K f hf g hg) hSmall)
    ((An).map_comp g f)

/-- Transport of the composition comparison along equality of separated scheme arrows
agrees with the comparison for the induced equality of analytic arrows. -/
theorem analytifiedEtaleRestrictionComp_of_eq {gf : Z ⟶ Y}
    (hgf : Etale gf.hom.left) (e : gf = g ≫ f) :
    analytifiedEtaleRestrictionComp K f hf hSmall A g hg ≪≫
        analytifiedEtaleRestrictionCongr K hSmall A
          (separated_compEtale K f hf g hg) hgf e.symm =
      EtaleSite.restrictionComp A
        (etale_localizedAnalytification_map K g hg hSmall)
        (etale_localizedAnalytification_map K f hf hSmall)
        (etale_localizedAnalytification_map K gf hgf hSmall)
        ((congrArg (An).map e).trans ((An).map_comp g f)) := by
  subst gf
  change analytifiedEtaleRestrictionComp K f hf hSmall A g hg ≪≫ Iso.refl _ =
    analytifiedEtaleRestrictionComp K f hf hSmall A g hg
  simp

private abbrev analyticRestrictionAdj :=
  EtaleSite.postcomposeEtaleAdjunction ((An).map f) A (etale_localizedAnalytification_map K f hf hSmall)

private abbrev separatedRestrictionAdj :=
  (separatedEtalePostcomposeAdj K f hf).sheafPushforwardContinuous (E := A) (J X) (J Y)

private def analytificationDirectImagePostcomposeHom :
    TwoSquare (separatedAnalyticEtaleDirectImage K Y hSmall A)
      (analytifiedEtaleRestriction K f hf hSmall A) (separatedRestriction K f hf A)
      (separatedAnalyticEtaleDirectImage K X hSmall A) := by
  let F := separatedEtaleAnalytification K X hSmall
  let G := EtaleSite.postcomposeEtale (etale_localizedAnalytification_map K f hf hSmall)
  let F' := separatedEtalePostcompose K f hf
  let G' := separatedEtaleAnalytification K Y hSmall
  let : (F ⋙ G).IsContinuous (J X) (Jₐ Y) := Functor.isContinuous_comp F G (J X) (Jₐ X) (Jₐ Y)
  let : (F' ⋙ G').IsContinuous (J X) (Jₐ Y) :=
    Functor.isContinuous_comp F' G' (J X) (J Y) (Jₐ Y)
  exact Functor.sheafPushforwardContinuousNatTrans
    (separatedEtaleAnalytificationPostcomposeIso K f hf hSmall).hom A (J X) (Jₐ Y)

private theorem analytificationDirectImagePostcomposeHom_id (X : Sep) :
    (TwoSquare.vId (separatedAnalyticEtaleDirectImage K X hSmall A)).whiskerRight
        (separatedRestrictionId K A X).hom =
      (analytificationDirectImagePostcomposeHom K (𝟙 X) (separated_identityEtale K X) hSmall A).whiskerLeft
        (analytifiedEtaleRestrictionId K hSmall A X).hom := by
  apply NatTrans.ext
  funext F
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  dsimp [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vId,
    separatedRestrictionId, analytifiedEtaleRestrictionId, EtaleSite.restrictionId,
    analytificationDirectImagePostcomposeHom, separatedAnalyticEtaleDirectImage,
    Functor.sheafPushforwardContinuousId', Functor.sheafPushforwardContinuousId,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans]
  simp only [Category.comp_id, ← F.obj.map_comp, ← op_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp [separatedEtaleAnalytificationPostcomposeIso]
  exact (An).map_id U.unop.left

private theorem analytificationDirectImagePostcomposeHom_comp :
    (analytificationDirectImagePostcomposeHom K (g ≫ f) (separated_compEtale K f hf g hg)
      hSmall A).whiskerRight (separatedRestrictionComp K f hf A g hg).hom =
      ((analytificationDirectImagePostcomposeHom K f hf hSmall A).vComp
        (analytificationDirectImagePostcomposeHom K g hg hSmall A)).whiskerLeft
          (analytifiedEtaleRestrictionComp K f hf hSmall A g hg).hom := by
  apply NatTrans.ext
  funext F
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  dsimp [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp,
    separatedRestrictionComp, analytifiedEtaleRestrictionComp, EtaleSite.restrictionComp,
    analytificationDirectImagePostcomposeHom, separatedAnalyticEtaleDirectImage,
    Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans]
  simp only [Category.id_comp, Category.comp_id, ← F.obj.map_comp, ← op_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp [separatedEtaleAnalytificationPostcomposeIso]
  exact (An).map_id U.unop.left

private def analytificationDirectImageBaseChangeIso :
    EtaleSite.baseChangeDirectImage ((An).map f) A ⋙ separatedAnalyticEtaleDirectImage K Y hSmall A ≅
      separatedAnalyticEtaleDirectImage K X hSmall A ⋙ separatedDirectImage K f A := by
  let F := separatedEtaleBaseChange K f
  let G := separatedEtaleAnalytification K X hSmall
  let F' := separatedEtaleAnalytification K Y hSmall
  let G' := EtaleSite.baseChange ((An).map f)
  let : (F ⋙ G).IsContinuous (J Y) (Jₐ X) := Functor.isContinuous_comp F G (J Y) (J X) (Jₐ X)
  let : (F' ⋙ G').IsContinuous (J Y) (Jₐ X) :=
    Functor.isContinuous_comp F' G' (J Y) (Jₐ Y) (Jₐ X)
  exact Functor.sheafPushforwardContinuousComp F' G' A (J Y) (Jₐ Y) (Jₐ X) ≪≫
    (Functor.sheafPushforwardContinuousComp' (separatedEtaleAnalytificationBaseChangeIso K f hSmall)
      A (J Y) (J X) (Jₐ X)).symm

set_option maxHeartbeats 750000 in
private theorem analytificationDirectImage_mate :
    mateEquiv (analyticRestrictionAdj K f hf hSmall A) (separatedRestrictionAdj K f hf A)
      (analytificationDirectImagePostcomposeHom K f hf hSmall A) =
        (analytificationDirectImageBaseChangeIso K f hSmall A).hom := by
  apply NatTrans.ext
  funext F
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let a := separatedEtalePostcomposeAdj K f hf
  let b := analyticPostcomposeSiteAdj K f hf hSmall
  let θ := (separatedEtaleAnalytificationPostcomposeIso K f hf hSmall).hom
  let G := separatedEtaleAnalytification K X hSmall
  let H := separatedEtaleAnalytification K Y hSmall
  let Q := EtaleSite.baseChange ((An).map f)
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.leftUnitor_hom_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    NatTrans.id_app, Category.id_comp]
  simp only [separatedRestrictionAdj, analyticRestrictionAdj, EtaleSite.postcomposeEtaleAdjunction,
    Adjunction.sheafPushforwardContinuous_unit_app_hom_app,
    Adjunction.sheafPushforwardContinuous_counit_app_hom_app,
    Functor.sheafPushforwardContinuous_map_hom_app,
    analytificationDirectImagePostcomposeHom, Functor.sheafPushforwardContinuousNatTrans_app_hom,
    Functor.whiskerRight_app, Functor.comp_obj, separatedAnalyticEtaleDirectImage,
    EtaleSite.baseChangeDirectImage, sheafToPresheaf, ObjectProperty.ι_obj,
    Functor.sheafPushforwardContinuous_obj_obj_map, Functor.sheafPushforwardContinuous_obj_obj_obj,
    NatTrans.op_app, Opposite.unop_op, Quiver.Hom.unop_op, Category.id_comp]
  change F.obj.map (Q.map (H.map (a.counit.app U.unop))).op ≫
      F.obj.map (Q.map (θ.app ((separatedEtaleBaseChange K f).obj U.unop))).op ≫
      F.obj.map (b.unit.app (G.obj ((separatedEtaleBaseChange K f).obj U.unop))).op ≫ 𝟙 _ = _
  rw [Category.comp_id]
  trans
    F.obj.map ((separatedEtaleAnalytificationBaseChangeIso K f hSmall).hom.app U.unop).op
  · rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp]
    apply congrArg (fun g : G.obj ((separatedEtaleBaseChange K f).obj U.unop) ⟶
      Q.obj (H.obj U.unop) => F.obj.map g.op)
    rw [← separatedEtaleAnalytification_mate K f hf hSmall]
    simp only [mateEquiv_apply, NatTrans.comp_app, Functor.rightUnitor_inv_app,
      Functor.leftUnitor_hom_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map, Functor.comp_obj,
      Category.id_comp, Category.assoc]
    exact congrArg
      (fun m => b.unit.app (G.obj ((separatedEtaleBaseChange K f).obj U.unop)) ≫
        Q.map (θ.app ((separatedEtaleBaseChange K f).obj U.unop)) ≫ m)
      (Category.comp_id (Q.map (H.map (a.counit.app U.unop)))).symm
  · simp only [analytificationDirectImageBaseChangeIso, Iso.trans_hom, Iso.symm_hom,
      Functor.sheafPushforwardContinuousComp', Iso.trans_inv, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom,
      Functor.sheafPushforwardContinuousComp, Iso.refl_hom, Iso.refl_inv,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, Category.id_comp]
    exact (Category.comp_id _).symm

open Langlands.Geometry in
omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separatedRestrictionId_app (X : Sep)
    (F : Sheaf X.obj.left.smallEtaleTopology A) :
    (separatedRestrictionId K A X).hom.app ((restrictAlgebraicEtaleSheaf K X A).obj F) =
      (restrictAlgebraicEtaleSheaf K X A).map ((EtalePullback.restrictionId A).hom.app F) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  dsimp [separatedRestrictionId, restrictAlgebraicEtaleSheaf, EtalePullback.restrictionId,
    Functor.sheafPushforwardContinuousId', Functor.sheafPushforwardContinuousId,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans]
  simp only [Category.comp_id]
  congr 1

open Langlands.Geometry in
omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem separatedRestrictionComp_app (F : Sheaf Y.obj.left.smallEtaleTopology A) :
    letI : Etale f.hom.left := hf
    letI : Etale g.hom.left := hg
    (separatedRestrictionComp K f hf A g hg).hom.app ((restrictAlgebraicEtaleSheaf K Y A).obj F) =
      (restrictAlgebraicEtaleSheaf K Z A).map
        ((EtalePullback.restrictionComp f.hom.left A g.hom.left).hom.app F) := by
  let : Etale f.hom.left := hf
  let : Etale g.hom.left := hg
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  dsimp [separatedRestrictionComp, restrictAlgebraicEtaleSheaf, EtalePullback.restrictionComp,
    Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans]
  simp only [Category.id_comp]
  congr 1

section InverseImage

open Opposite

variable [HasWeakSheafify (etaleTopology ((localizedAnalytification K).obj X)) A]
  [HasWeakSheafify (etaleTopology ((localizedAnalytification K).obj Y)) A]
  [∀ P : (SeparatedAlgebraicEtale K X)ᵒᵖ ⥤ A,
    (separatedEtaleAnalytification K X hSmall).op.HasLeftKanExtension P]
  [∀ P : (SeparatedAlgebraicEtale K Y)ᵒᵖ ⥤ A,
    (separatedEtaleAnalytification K Y hSmall).op.HasLeftKanExtension P]

/-- The analytic inverse image of a separated algebraic étale sheaf commutes with restriction
along an étale morphism, by the comparison of direct images and their left adjoints. -/
def separatedAnalyticEtaleRestrictionIso :
    separatedAnalyticEtaleInverseImage K Y hSmall A ⋙ analytifiedEtaleRestriction K f hf hSmall A ≅
      separatedRestriction K f hf A ⋙ separatedAnalyticEtaleInverseImage K X hSmall A := by
  let a := (separatedAnalyticEtaleAdjunction K Y hSmall A).comp
    (analyticRestrictionAdj K f hf hSmall A)
  let b := (separatedRestrictionAdj K f hf A).comp
    (separatedAnalyticEtaleAdjunction K X hSmall A)
  exact ((conjugateIsoEquiv a b).symm (analytificationDirectImageBaseChangeIso K f hSmall A)).symm

/-- The inverse restriction comparison is the mate of the postcomposition square on sheaves. -/
theorem separatedAnalyticEtaleRestrictionIso_inv :
    (separatedAnalyticEtaleRestrictionIso K f hf hSmall A).inv =
      (mateEquiv (separatedAnalyticEtaleAdjunction K Y hSmall A)
        (separatedAnalyticEtaleAdjunction K X hSmall A)).symm
          (analytificationDirectImagePostcomposeHom K f hf hSmall A) := by
  change (conjugateEquiv ((separatedAnalyticEtaleAdjunction K Y hSmall A).comp
      (analyticRestrictionAdj K f hf hSmall A)) ((separatedRestrictionAdj K f hf A).comp
      (separatedAnalyticEtaleAdjunction K X hSmall A))).symm
        (analytificationDirectImageBaseChangeIso K f hSmall A).hom = _
  rw [← iterated_mateEquiv_conjugateEquiv_symm, ← analytificationDirectImage_mate K f hf hSmall A]
  simp only [Equiv.symm_apply_apply]

private theorem separatedAnalyticEtaleRestriction_inv_id :
    (TwoSquare.hId (separatedAnalyticEtaleInverseImage K X hSmall A)).whiskerTop
        (separatedRestrictionId K A X).hom =
      TwoSquare.whiskerBottom
        (separatedAnalyticEtaleRestrictionIso K (𝟙 X) (separated_identityEtale K X) hSmall A).inv
        (analytifiedEtaleRestrictionId K hSmall A X).hom := by
  let adj := separatedAnalyticEtaleAdjunction K X hSmall A
  apply mate_whisker_eq adj adj
  rw [mate_hId_vId, separatedAnalyticEtaleRestrictionIso_inv, Equiv.apply_symm_apply]
  exact analytificationDirectImagePostcomposeHom_id K hSmall A X

variable [HasWeakSheafify (etaleTopology ((localizedAnalytification K).obj Z)) A]
  [∀ P : (SeparatedAlgebraicEtale K Z)ᵒᵖ ⥤ A,
    (separatedEtaleAnalytification K Z hSmall).op.HasLeftKanExtension P]

private theorem separatedAnalyticEtaleRestriction_inv_comp :
    TwoSquare.whiskerTop
        (separatedAnalyticEtaleRestrictionIso K (g ≫ f) (separated_compEtale K f hf g hg) hSmall A).inv
        (separatedRestrictionComp K f hf A g hg).hom =
      (TwoSquare.hComp (separatedAnalyticEtaleRestrictionIso K f hf hSmall A).inv
        (separatedAnalyticEtaleRestrictionIso K g hg hSmall A).inv).whiskerBottom
          (analytifiedEtaleRestrictionComp K f hf hSmall A g hg).hom := by
  let adjY := separatedAnalyticEtaleAdjunction K Y hSmall A
  let adjX := separatedAnalyticEtaleAdjunction K X hSmall A
  let adjZ := separatedAnalyticEtaleAdjunction K Z hSmall A
  apply mate_whisker_eq adjY adjZ
  rw [mateEquiv_vcomp adjY adjX adjZ]
  simp only [separatedAnalyticEtaleRestrictionIso_inv, adjY, adjX, adjZ, Equiv.apply_symm_apply]
  exact analytificationDirectImagePostcomposeHom_comp K f hf hSmall A g hg

/-- Analytification of an ordinary algebraic étale sheaf commutes with restriction along an
étale map of separated schemes. The isomorphism is natural in the coefficient sheaf. -/
def analyticEtaleSheafRestrictionIso :
    letI : Etale f.hom.left := hf
    analyticEtaleSheaf K Y hSmall A ⋙ analytifiedEtaleRestriction K f hf hSmall A ≅
      Langlands.Geometry.EtalePullback.restriction f.hom.left A ⋙ analyticEtaleSheaf K X hSmall A := by
  letI : Etale f.hom.left := hf
  exact Functor.isoWhiskerLeft (restrictAlgebraicEtaleSheaf K Y A)
    (separatedAnalyticEtaleRestrictionIso K f hf hSmall A)

open Langlands.Geometry in
/-- Analytification respects the canonical identifications of identity restriction. -/
theorem analyticEtaleSheafRestriction_id
    (F : Sheaf X.obj.left.smallEtaleTopology A) :
    (analyticEtaleSheafRestrictionIso K (𝟙 X) (separated_identityEtale K X) hSmall A).hom.app F ≫
        (analyticEtaleSheaf K X hSmall A).map ((EtalePullback.restrictionId A).hom.app F) =
      (analytifiedEtaleRestrictionId K hSmall A X).hom.app
        ((analyticEtaleSheaf K X hSmall A).obj F) := by
  have h := congrArg (fun n => n.app ((restrictAlgebraicEtaleSheaf K X A).obj F))
    (separatedAnalyticEtaleRestriction_inv_id K hSmall A (X := X))
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, TwoSquare.hId_app,
    separatedRestrictionId_app] at h
  let F' := (restrictAlgebraicEtaleSheaf K X A).obj F
  let e := separatedAnalyticEtaleRestrictionIso K (𝟙 X) (separated_identityEtale K X) hSmall A
  let c := (analytifiedEtaleRestrictionId K hSmall A X).hom.app
    ((separatedAnalyticEtaleInverseImage K X hSmall A).obj F')
  let a := (separatedAnalyticEtaleInverseImage K X hSmall A).map
    ((restrictAlgebraicEtaleSheaf K X A).map ((EtalePullback.restrictionId A).hom.app F))
  have h' : a = e.inv.app F' ≫ c := (Category.comp_id a).symm.trans h
  change e.hom.app F' ≫ a = c
  rw [h', Iso.hom_inv_id_app_assoc]

open Langlands.Geometry in
/-- Analytifying a coefficient restriction along a composite gives the two successive
analytic comparisons under the canonical restriction composition isomorphisms. -/
theorem analyticEtaleSheafRestriction_comp (F : Sheaf Y.obj.left.smallEtaleTopology A) :
    letI : Etale f.hom.left := hf
    letI : Etale g.hom.left := hg
    let comp := (analytifiedEtaleRestrictionComp K f hf hSmall A g hg).hom
    let e := (analyticEtaleSheafRestrictionIso K (g ≫ f) (separated_compEtale K f hf g hg) hSmall A).hom
    let e_f := (analyticEtaleSheafRestrictionIso K f hf hSmall A).hom
    let e_g := (analyticEtaleSheafRestrictionIso K g hg hSmall A).hom
    comp.app ((analyticEtaleSheaf K Y hSmall A).obj F) ≫ e.app F =
      (analytifiedEtaleRestriction K g hg hSmall A).map (e_f.app F) ≫
        e_g.app ((EtalePullback.restriction f.hom.left A).obj F) ≫
        (analyticEtaleSheaf K Z hSmall A).map
          ((EtalePullback.restrictionComp f.hom.left A g.hom.left).hom.app F) := by
  let : Etale f.hom.left := hf
  let : Etale g.hom.left := hg
  have h := congrArg (fun n => n.app ((restrictAlgebraicEtaleSheaf K Y A).obj F))
    (separatedAnalyticEtaleRestriction_inv_comp K f hf hSmall A g hg)
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, TwoSquare.hComp_app,
    separatedRestrictionComp_app] at h
  let F' := (restrictAlgebraicEtaleSheaf K Y A).obj F
  let e := separatedAnalyticEtaleRestrictionIso K (g ≫ f) (separated_compEtale K f hf g hg) hSmall A
  let e_f := separatedAnalyticEtaleRestrictionIso K f hf hSmall A
  let e_g := separatedAnalyticEtaleRestrictionIso K g hg hSmall A
  let F'_X := (separatedRestriction K f hf A).obj F'
  let r := analytifiedEtaleRestriction K g hg hSmall A
  let c := (analytifiedEtaleRestrictionComp K f hf hSmall A g hg).hom.app
    ((separatedAnalyticEtaleInverseImage K Y hSmall A).obj F')
  let a := (separatedAnalyticEtaleInverseImage K Z hSmall A).map
    ((restrictAlgebraicEtaleSheaf K Z A).map
      ((EtalePullback.restrictionComp f.hom.left A g.hom.left).hom.app F))
  change c ≫ e.hom.app F' = r.map (e_f.hom.app F') ≫ e_g.hom.app F'_X ≫ a
  change a ≫ e.inv.app F' = (e_g.inv.app F'_X ≫ r.map (e_f.inv.app F')) ≫ c at h
  rw [← cancel_mono (e.inv.app F')]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc, ← r.map_comp, Iso.hom_inv_id_app, r.map_id]
  exact (Category.comp_id c).trans (Category.id_comp c).symm

end InverseImage

end Langlands.Analytic.SchemeAnalytification
