import Langlands.AbelianScheme.NumberFieldFiniteEtaleModelFamily

/-! # Localizing number-field model families at a finite place -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Global

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

variable {K : Type u} [Field K] [NumberField K]

local notation "𝒪[" S "]" => Set.integer (R := NumberField.RingOfIntegers K) S K
local notation "B[" S "]" => Spec (CommRingCat.of (𝒪[S]))
local notation "η[" S "]" => Spec.map
  (CommRingCat.ofHom (Subring.subtype (Subalgebra.toSubring (𝒪[S]))))

/-- The map from the spectrum of the localization at a place `v ∉ S` to the
spectrum of the `S`-integers. -/
def placeLocalizationMap (S : Finset (FinitePlace K)) (v : FinitePlace K) (hv : v ∉ S) :
    Spec (.of (v.valuationSubringAtPrime K)) ⟶ B[S] :=
  Spec.map (CommRingCat.ofHom
    (integerToValuationSubringAtPrime (S : Set (FinitePlace K)) v (by exact_mod_cast hv)))

/-- The generic point of the spectrum of the localization at `v`. -/
abbrev placeGenericMap (v : FinitePlace K) :
    Spec (.of K) ⟶ Spec (.of (v.valuationSubringAtPrime K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (v.valuationSubringAtPrime K) K))

theorem placeGenericMap_comp_localizationMap (S : Finset (FinitePlace K)) (v : FinitePlace K)
    (hv : v ∉ S) : placeGenericMap v ≫ placeLocalizationMap S v hv = η[S] := by
  simp only [placeGenericMap, placeLocalizationMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [algebraMap_comp_integerToValuationSubringAtPrime]

namespace NumberFieldAbelianModel

variable {S : Finset (FinitePlace K)} {X : Over (Spec (.of K))} {A : AbelianScheme X.left}
  (M : NumberFieldAbelianModel S X A)

/-- The inclusion of the original scheme as the generic fibre of the model. -/
def genericMap : X.left ⟶ M.model.left :=
  M.genericIso.inv.left ≫ pullback.fst M.model.hom η[S]

theorem genericMap_comp_hom : M.genericMap ≫ M.model.hom = X.hom ≫ η[S] := by
  have hX : M.genericIso.inv.left ≫ pullback.snd M.model.hom η[S] = X.hom :=
    Over.w M.genericIso.inv
  rw [genericMap, Category.assoc, pullback.condition, ← Category.assoc, hX]

theorem genericMap_isPullback : IsPullback M.genericMap X.hom M.model.hom η[S] := by
  let e₁ : pullback M.model.hom η[S] ≅ X.left := (Over.forget _).mapIso M.genericIso
  refine (IsPullback.of_hasPullback M.model.hom η[S]).of_iso e₁
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    change pullback.fst _ _ = e₁.hom ≫ M.genericIso.inv.left ≫ pullback.fst _ _
    rw [← Category.assoc]
    change pullback.fst _ _ = (e₁.hom ≫ e₁.inv) ≫ pullback.fst _ _
    rw [e₁.hom_inv_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Over.w M.genericIso.hom).symm

variable (v : FinitePlace K) (hv : v ∉ S)

/-- The localization of the model at a finite place `v ∉ S`. -/
def placeModel : Scheme.{u} := pullback M.model.hom (placeLocalizationMap S v hv)

/-- The structure morphism of the localized model. -/
def placeStructure : M.placeModel v hv ⟶ Spec (.of (v.valuationSubringAtPrime K)) :=
  pullback.snd M.model.hom (placeLocalizationMap S v hv)

/-- The projection from the localized model to the original model. -/
def placeProjection : M.placeModel v hv ⟶ M.model.left :=
  pullback.fst M.model.hom (placeLocalizationMap S v hv)

instance placeStructure_smooth : Smooth (M.placeStructure v hv) := by
  have := M.smooth
  exact MorphismProperty.pullback_snd _ _ inferInstance

instance placeStructure_isProper : IsProper (M.placeStructure v hv) := by
  have := M.proper
  exact MorphismProperty.pullback_snd _ _ inferInstance

/-- The inclusion of the original scheme as the generic fibre of the localized model. -/
def placeGeneric : X.left ⟶ M.placeModel v hv :=
  pullback.lift M.genericMap (X.hom ≫ placeGenericMap v) (by
    rw [genericMap_comp_hom, Category.assoc, placeGenericMap_comp_localizationMap])

@[reassoc (attr := simp)]
theorem placeGeneric_projection :
    M.placeGeneric v hv ≫ M.placeProjection v hv = M.genericMap :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem placeGeneric_structure :
    M.placeGeneric v hv ≫ M.placeStructure v hv = X.hom ≫ placeGenericMap v :=
  pullback.lift_snd _ _ _

theorem placeGeneric_isPullback :
    IsPullback (M.placeGeneric v hv) X.hom (M.placeStructure v hv) (placeGenericMap v) := by
  refine IsPullback.of_right (h₁₂ := M.placeProjection v hv)
    (h₂₂ := placeLocalizationMap S v hv) ?_ (M.placeGeneric_structure v hv)
    (IsPullback.of_hasPullback M.model.hom (placeLocalizationMap S v hv))
  rw [M.placeGeneric_projection v hv, placeGenericMap_comp_localizationMap]
  exact M.genericMap_isPullback

/-- The abelian scheme on the localized model. -/
def placeExtension : AbelianScheme (M.placeModel v hv) :=
  (Langlands.AbelianScheme.baseChange (M.placeProjection v hv)).obj M.extension

/-- The localized abelian scheme restricts to the given abelian scheme on the
generic fibre. -/
def placeAbelianGenericIso :
    (Langlands.AbelianScheme.baseChange (M.placeGeneric v hv)).obj (M.placeExtension v hv) ≅ A :=
  (baseChangeCompIso _ _ M.extension).symm ≪≫
    eqToIso (congrArg (fun g => (Langlands.AbelianScheme.baseChange g).obj M.extension)
      (M.placeGeneric_projection v hv)) ≪≫ M.abelianGenericIso

variable {X' : Over (Spec (.of K))} {A' : AbelianScheme X'.left}
  {M' : NumberFieldAbelianModel S X' A'} (gS : M.model ⟶ M'.model)

/-- The localization at `v` of a morphism of models. -/
def placeArrow : M.placeModel v hv ⟶ M'.placeModel v hv :=
  pullback.map _ _ _ _ gS.left (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Over.w gS])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem placeArrow_projection :
    M.placeArrow v hv gS ≫ M'.placeProjection v hv = M.placeProjection v hv ≫ gS.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem placeArrow_structure :
    M.placeArrow v hv gS ≫ M'.placeStructure v hv = M.placeStructure v hv := by
  rw [placeArrow, placeStructure, pullback.lift_snd, Category.comp_id]
  rfl

/-- The localized arrow is the base change of the original arrow. -/
theorem placeArrow_isPullback :
    IsPullback (M.placeArrow v hv gS) (M.placeProjection v hv) (M'.placeProjection v hv)
      gS.left := by
  refine IsPullback.of_right (h₁₂ := M'.placeStructure v hv) (h₂₂ := M'.model.hom)
    (v₁₃ := placeLocalizationMap S v hv) ?_ (M.placeArrow_projection v hv gS)
    (IsPullback.of_hasPullback M'.model.hom (placeLocalizationMap S v hv)).flip
  rw [M.placeArrow_structure v hv gS, Over.w gS]
  exact (IsPullback.of_hasPullback M.model.hom (placeLocalizationMap S v hv)).flip

theorem placeArrow_etale [Etale gS.left] : Etale (M.placeArrow v hv gS) :=
  MorphismProperty.of_isPullback (M.placeArrow_isPullback v hv gS).flip inferInstance

theorem placeArrow_isFinite [IsFinite gS.left] : IsFinite (M.placeArrow v hv gS) :=
  MorphismProperty.of_isPullback (M.placeArrow_isPullback v hv gS).flip inferInstance

/-- A morphism of models compatible with a morphism of generic fibres gives
a localized arrow compatible with the generic inclusions. -/
theorem placeGeneric_placeArrow (g : X ⟶ X')
    (hg : (Over.pullback η[S]).map gS ≫ M'.genericIso.hom = M.genericIso.hom ≫ g) :
    M.placeGeneric v hv ≫ M.placeArrow v hv gS = g.left ≫ M'.placeGeneric v hv := by
  have hinv : M.genericIso.inv ≫ (Over.pullback η[S]).map gS = g ≫ M'.genericIso.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hg, Iso.inv_hom_id_assoc]
  have hinvL := congrArg CommaMorphism.left hinv
  simp only [Over.comp_left] at hinvL
  apply pullback.hom_ext
  · change (M.placeGeneric v hv ≫ M.placeArrow v hv gS) ≫ M'.placeProjection v hv =
      (g.left ≫ M'.placeGeneric v hv) ≫ M'.placeProjection v hv
    have hfst : pullback.fst M.model.hom η[S] ≫ gS.left =
        ((Over.pullback η[S]).map gS).left ≫ pullback.fst M'.model.hom η[S] := by
      simp only [Over.pullback_map_left, pullback.lift_fst]
    rw [Category.assoc, placeArrow_projection, placeGeneric_projection_assoc, Category.assoc,
      placeGeneric_projection, genericMap, genericMap, Category.assoc, hfst,
      ← Category.assoc, hinvL, Category.assoc]
  · change (M.placeGeneric v hv ≫ M.placeArrow v hv gS) ≫ M'.placeStructure v hv =
      (g.left ≫ M'.placeGeneric v hv) ≫ M'.placeStructure v hv
    rw [Category.assoc, placeArrow_structure, placeGeneric_structure, Category.assoc,
      placeGeneric_structure, ← Category.assoc, Over.w g]

end NumberFieldAbelianModel

/-- **Models at finite places of a family with finite étale arrows.** Let finitely
many smooth proper schemes over a number field `K` carry abelian schemes, and let
finitely many étale arrows between them be given. Outside a finite set of finite
places, at each place `v` there are smooth proper models over the localization at
`v` carrying extensions of the abelian schemes, together with finite étale arrows
between the models over the localization which restrict to the given arrows on
the generic fibres. -/
theorem exists_placeModelFamily_with_etaleArrows {ι : Type v} [Finite ι]
    {α : Type w} [Finite α] (X : ι → Over (Spec (.of K)))
    (A : ∀ i, AbelianScheme (X i).left) [∀ i, Smooth (X i).hom] [∀ i, IsProper (X i).hom]
    (source target : α → ι) (g : ∀ a, X (source a) ⟶ X (target a))
    (hg : ∀ a, Etale (g a).left) :
    ∃ S : Finset (FinitePlace K), ∀ v : FinitePlace K, v ∉ S →
      ∃ (𝒳 : ι → Scheme.{u}) (f : ∀ i, 𝒳 i ⟶ Spec (.of (v.valuationSubringAtPrime K)))
        (j : ∀ i, (X i).left ⟶ 𝒳 i) (B : ∀ i, AbelianScheme (𝒳 i))
        (gv : ∀ a, 𝒳 (source a) ⟶ 𝒳 (target a)),
        (∀ i, Smooth (f i) ∧ IsProper (f i) ∧
          IsPullback (j i) (X i).hom (f i) (placeGenericMap v) ∧
          Nonempty ((Langlands.AbelianScheme.baseChange (j i)).obj (B i) ≅ A i)) ∧
        ∀ a, Etale (gv a) ∧ IsFinite (gv a) ∧ gv a ≫ f (target a) = f (source a) ∧
          j (source a) ≫ gv a = (g a).left ≫ j (target a) := by
  obtain ⟨S, M, gS, hgS⟩ :=
    exists_numberFieldAbelianModelFamily_with_etaleArrows X A source target g hg
  refine ⟨S, fun v hv => ⟨fun i => (M i).placeModel v hv, fun i => (M i).placeStructure v hv,
    fun i => (M i).placeGeneric v hv, fun i => (M i).placeExtension v hv,
    fun a => (M (source a)).placeArrow v hv (M' := M (target a)) (gS a),
    fun i => ⟨inferInstance, inferInstance, (M i).placeGeneric_isPullback v hv,
      ⟨(M i).placeAbelianGenericIso v hv⟩⟩, fun a => ?_⟩⟩
  obtain ⟨he, hf, hc⟩ := hgS a
  have := he
  have := hf
  exact ⟨(M (source a)).placeArrow_etale v hv (gS a),
    (M (source a)).placeArrow_isFinite v hv (gS a),
    (M (source a)).placeArrow_structure v hv (gS a),
    (M (source a)).placeGeneric_placeArrow v hv (gS a) (g a) hc⟩

end Langlands.AbelianScheme
