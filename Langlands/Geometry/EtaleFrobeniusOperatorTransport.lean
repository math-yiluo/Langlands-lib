import Langlands.Geometry.EtaleSmoothProperPurity
import Langlands.Geometry.EtaleFrobeniusCoefficientBaseChange
import Langlands.Geometry.EtaleFrobeniusLocalNaturality
import Langlands.Geometry.EtaleCoefficientDiagramCohomologyPullback

/-! # Transport of the Frobenius operators along a morphism of geometric fibres -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusOperatorTransport

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz EtaleSmoothProperPurity
open EtaleCorrespondenceCoefficientRefinement

universe u wX wZ wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Conjugacy

variable {𝒪 : Type u} [CommRing 𝒪]

/-- Isomorphic diagrams of modules with intertwined endomorphisms give conjugate
endomorphisms of the scalar extensions of their inverse limits. -/
theorem exists_linearEquiv_conj_of_intertwines (K : Type u) [Field K] [Algebra 𝒪 K]
    {D E : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪} (e : D ≅ E) (T : D ⟶ D) (U : E ⟶ E)
    (h : T ≫ e.hom = e.hom ≫ U) :
    ∃ eK : lambdaSpace K D ≃ₗ[K] lambdaSpace K E,
      eK.toLinearMap ∘ₗ (limMap T).hom.baseChange K =
        (limMap U).hom.baseChange K ∘ₗ eK.toLinearMap := by
  refine ⟨((lim.mapIso e).toLinearEquiv).baseChange 𝒪 K, ?_⟩
  have hl := congrArg (fun (t : D ⟶ E) => (lim.map t).hom) h
  simp only [Functor.map_comp, ModuleCat.hom_comp] at hl
  have hk := congrArg (fun t => LinearMap.baseChange K t) hl
  simp only [LinearMap.baseChange_comp] at hk
  exact hk

end Conjugacy

section IsoPullback

variable {X Z : Scheme.{u}} (R : Type u) [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

@[reassoc]
private theorem cohomologyPullback_congr {f f' : Z ⟶ X} (h : f = f') (q : ℕ)
    (F : ModuleSheaf X R) :
    (cohomologyPullback f R q).app F ≫
        (cohomology Z R q).map ((inverseImageCongr R h).hom.app F) =
      (cohomologyPullback f' R q).app F := by
  subst h
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

private theorem cohomologyPullback_hom_inv (e : Z ≅ X) (q : ℕ) (F : ModuleSheaf X R) :
    (cohomologyPullback e.hom R q).app F ≫
        (cohomologyPullback e.inv R q).app ((inverseImage e.hom R).obj F) ≫
        (cohomology X R q).map ((inverseImageComp R e.hom e.inv).hom.app F ≫
          (inverseImageCongr R e.inv_hom_id).hom.app F ≫ (inverseImageId R X).hom.app F) =
      𝟙 _ := by
  rw [Functor.map_comp, Functor.map_comp, cohomologyPullback_comp_assoc,
    cohomologyPullback_congr_assoc, cohomologyPullback_id]

/-- Cohomological pullback along an isomorphism of schemes is an isomorphism in every
degree. -/
theorem isIso_cohomologyPullback_app_of_iso (e : Z ≅ X) (q : ℕ) (F : ModuleSheaf X R) :
    IsIso ((cohomologyPullback e.hom R q).app F) := by
  have isoEpi : ∀ {A B : ModuleCat.{u} R} (i : A ≅ B), Epi i.hom :=
    fun i => @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom i)
  let G := (inverseImage e.hom R).obj F
  let F' := (inverseImage e.inv R).obj G
  let c : (inverseImage e.hom R).obj F' ≅ G :=
    (inverseImageComp R e.inv e.hom).app G ≪≫
      (inverseImageCongr R e.hom_inv_id).app G ≪≫ (inverseImageId R Z).app G
  have h2 : (cohomologyPullback e.inv R q).app G ≫
      ((cohomologyPullback e.hom R q).app F' ≫ (cohomology Z R q).map c.hom) = 𝟙 _ :=
    cohomologyPullback_hom_inv R e.symm q G
  have hF' : Epi ((cohomologyPullback e.hom R q).app F') := by
    have hfac : (cohomologyPullback e.hom R q).app F' =
        ((cohomologyPullback e.hom R q).app F' ≫ (cohomology Z R q).map c.hom) ≫
          (cohomology Z R q).map c.inv := by
      rw [Category.assoc, ← Functor.map_comp, c.hom_inv_id, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    rw [hfac]
    exact epi_comp' (SplitEpi.epi ⟨_, h2⟩) (isoEpi ((cohomology Z R q).mapIso c.symm))
  let u : F' ≅ F :=
    (inverseImageComp R e.hom e.inv).app F ≪≫
      (inverseImageCongr R e.inv_hom_id).app F ≪≫ (inverseImageId R X).app F
  have hn := (cohomologyPullback e.hom R q).naturality u.hom
  dsimp only [Functor.comp_map] at hn
  have hF : Epi ((cohomologyPullback e.hom R q).app F) := by
    have hfac : (cohomologyPullback e.hom R q).app F =
        (cohomology X R q).map u.inv ≫ (cohomologyPullback e.hom R q).app F' ≫
          (cohomology Z R q).map ((inverseImage e.hom R).map u.hom) := by
      rw [← hn, ← Functor.map_comp_assoc, u.inv_hom_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).symm
    rw [hfac]
    exact epi_comp' (isoEpi ((cohomology X R q).mapIso u.symm))
      (epi_comp' hF' (isoEpi ((cohomology Z R q).mapIso ((inverseImage e.hom R).mapIso u))))
  exact @isIso_of_epi_of_isSplitMono _ _ _ _ _ hF
    (IsSplitMono.mk' ⟨_, cohomologyPullback_hom_inv R e q F⟩)

end IsoPullback

section Cohomology

variable {𝒪 : Type u} [CommRing 𝒪]

local notation "I[" f "]" => inverseImage f 𝒪

private theorem squareInverseImageMap_eq {A B C D : Scheme.{u}}
    (f : B ⟶ A) (i : C ⟶ A) (j : D ⟶ B) (g : D ⟶ C) (h : g ≫ i = j ≫ f)
    (L : ModuleSheaf A 𝒪) :
    squareInverseImageMap 𝒪 f g i j h L = (inverseImageSquare 𝒪 f i j g h.symm).hom.app L := by
  simp only [squareInverseImageMap, inverseImageSquare, projectionInverseImageIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    inverseImageCongr_inv_app]

variable {X X' : Scheme.{u}} [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
  [HasDerivedCategory.{wZ} (ModuleSheaf X' 𝒪)] [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]

/-- Cohomological pullback along `p` intertwines the Frobenius operator of `(S, φ)` with the
Frobenius operator of the pulled back system with the pulled back Frobenius structure. -/
theorem frobeniusOperator_comp_cohomologyPullback {p : X' ⟶ X} {F : X ⟶ X} {F' : X' ⟶ X'}
    (hf : F' ≫ p = p ≫ F) {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} (φ : S ⋙ I[F] ⟶ S) (i : ℕ) :
    frobeniusOperator i φ ≫ (Functor.whiskerLeft S (cohomologyPullback p 𝒪 i) ≫
        (Functor.associator S I[p] (cohomology X' 𝒪 i)).inv) =
      (Functor.whiskerLeft S (cohomologyPullback p 𝒪 i) ≫
          (Functor.associator S I[p] (cohomology X' 𝒪 i)).inv) ≫
        frobeniusOperator (S := S ⋙ I[p]) i (frobeniusCoefficientPullback hf φ) := by
  refine NatTrans.ext (funext fun n => ?_)
  have hsq := cohomologyPullbackWithCoefficients_square 𝒪 p p F F' hf.symm i (φ.app n)
  rw [squareInverseImageMap_eq] at hsq
  simp only [cohomologyPullbackWithCoefficients] at hsq
  simp only [Category.assoc, Functor.map_comp] at hsq
  simp only [frobeniusOperator, frobeniusCoefficientPullback, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Category.comp_id, Category.assoc, Functor.map_comp]
  erw [Category.id_comp]
  exact hsq

/-- The Frobenius operator is natural in the system for maps compatible with the
Frobenius structures. -/
theorem frobeniusOperator_naturality {F : X ⟶ X} {S T : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} (e : S ⟶ T)
    (φ : S ⋙ I[F] ⟶ S) (ψ : T ⋙ I[F] ⟶ T)
    (h : Functor.whiskerRight e I[F] ≫ ψ = φ ≫ e) (i : ℕ) :
    frobeniusOperator i φ ≫ Functor.whiskerRight e (cohomology X 𝒪 i) =
      Functor.whiskerRight e (cohomology X 𝒪 i) ≫ frobeniusOperator i ψ := by
  refine NatTrans.ext (funext fun n => ?_)
  have hn := congrArg (fun t => t.app n) h
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hn
  simp only [frobeniusOperator, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc]
  rw [cohomologyPullback_naturality_assoc, ← Functor.map_comp, ← Functor.map_comp]
  erw [hn]

/-- **Transport of the Frobenius operator along an isomorphism.** Let `g : X' ≅ X` intertwine
`F'` and `F`, and let `Ψ : g^* S ≅ S'` carry the pulled back Frobenius structure of `φ` to `φ'`.
For every degree the Frobenius operators of `(S, φ)` and `(S', φ')` on the scalar extensions of
the inverse limits of the cohomology modules are conjugate. -/
theorem exists_frobeniusOperator_conj (K : Type u) [Field K] [Algebra 𝒪 K]
    (g : X' ≅ X) {F : X ⟶ X} {F' : X' ⟶ X'} (hf : F' ≫ g.hom = g.hom ≫ F)
    {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} {S' : ℕᵒᵖ ⥤ ModuleSheaf X' 𝒪}
    (φ : S ⋙ I[F] ⟶ S) (φ' : S' ⋙ I[F'] ⟶ S') (Ψ : S ⋙ I[g.hom] ≅ S')
    (hΨ : Functor.whiskerRight Ψ.hom I[F'] ≫ φ' = frobeniusCoefficientPullback hf φ ≫ Ψ.hom)
    (i : ℕ) :
    ∃ e : lambdaSpace K (S ⋙ cohomology X 𝒪 i) ≃ₗ[K] lambdaSpace K (S' ⋙ cohomology X' 𝒪 i),
      e.toLinearMap ∘ₗ (limMap (frobeniusOperator i φ)).hom.baseChange K =
        (limMap (frobeniusOperator i φ')).hom.baseChange K ∘ₗ e.toLinearMap := by
  have hA : IsIso (Functor.whiskerLeft S (cohomologyPullback g.hom 𝒪 i) ≫
      (Functor.associator S I[g.hom] (cohomology X' 𝒪 i)).inv) := by
    have : ∀ n, IsIso ((Functor.whiskerLeft S (cohomologyPullback g.hom 𝒪 i) ≫
        (Functor.associator S I[g.hom] (cohomology X' 𝒪 i)).inv).app n) := fun n => by
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app]
      erw [Category.comp_id]
      exact isIso_cohomologyPullback_app_of_iso 𝒪 g i (S.obj n)
    exact NatIso.isIso_of_isIso_app _
  refine exists_linearEquiv_conj_of_intertwines K
    (asIso (Functor.whiskerLeft S (cohomologyPullback g.hom 𝒪 i) ≫
      (Functor.associator S I[g.hom] (cohomology X' 𝒪 i)).inv) ≪≫
      Functor.isoWhiskerRight Ψ (cohomology X' 𝒪 i)) _ _ ?_
  simp only [Iso.trans_hom, asIso_hom, Functor.isoWhiskerRight_hom, Category.assoc]
  rw [reassoc_of% (frobeniusOperator_comp_cohomologyPullback hf φ i),
    frobeniusOperator_naturality Ψ.hom _ _ hΨ i]

end Cohomology

section Local

variable {𝒪 : Type u} [CommRing 𝒪]

local notation "I[" f "]" => inverseImage f 𝒪

/-- An isomorphism of systems compatible with the Frobenius structures and the
correspondence maps intertwines the local operators. -/
theorem localOperator_comp_pointCoefficientSectionsIso {X C : Scheme.{u}} {c₁ c₂ : C ⟶ X}
    {F : X ⟶ X} {S T : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} {Ω : Type u} [Field Ω] (e : S ≅ T)
    (φ : S ⋙ I[F] ⟶ S) (ψ : T ⋙ I[F] ⟶ T)
    (α : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) (β : T ⋙ I[c₂] ⟶ T ⋙ I[c₁])
    (hφ : Functor.whiskerRight e.hom I[F] ≫ ψ = φ ≫ e.hom)
    (hα : Functor.whiskerRight e.hom I[c₂] ≫ β = α ≫ Functor.whiskerRight e.hom I[c₁])
    (y : Spec (.of Ω) ⟶ C) (hy : y ≫ c₁ = (y ≫ c₂) ≫ F) :
    localOperator φ α y hy ≫ (pointCoefficientSectionsIso e c₁ y).hom =
      (pointCoefficientSectionsIso e c₁ y).hom ≫ localOperator ψ β y hy := by
  let Q := sections (Spec (.of Ω)) 𝒪
  refine NatTrans.ext (funext fun k => ?_)
  have hr := congrArg (fun t => t.app k) hφ
  have hc := congrArg (fun t => t.app k) hα
  have hs := (inverseImageSquare 𝒪 c₁ F y (y ≫ c₂) hy).hom.naturality (e.hom.app k)
  have ht := (inverseImageComp 𝒪 c₂ y).inv.naturality (e.hom.app k)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.comp_map] at hr hc hs ht
  simp only [localOperator, pointCoefficientSectionsIso, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
  rw [← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  simp only [Category.assoc]
  rw [reassoc_of% hs, ← I[y ≫ c₂].map_comp_assoc, hr, I[y ≫ c₂].map_comp,
    Category.assoc, reassoc_of% ht,
    ← I[y].map_comp (I[c₂].map (e.hom.app k)) (β.app k), hc, I[y].map_comp]

variable {X X' : Scheme.{u}}

/-- The correspondence coefficient of the identity correspondence, pulled back along a
morphism, is the identity. -/
theorem correspondenceCoefficient_id {p : X' ⟶ X} {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (h : 𝟙 X' ≫ p = p ≫ 𝟙 X) :
    correspondenceCoefficient (L := S) h h (𝟙 (S ⋙ I[𝟙 X])) = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ?_)
  simp only [correspondenceCoefficient, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatTrans.id_app, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Iso.hom_inv_id_app]
  rfl

/-- **Transport of the local operator.** Let `p : X' ⟶ X` intertwine `F'` and `F`, let
`Ψ : p^* S ≅ S'` carry the pulled back Frobenius structure of `φ` to `φ'`, let
`e : Spec Ω' ≅ Spec Ω` and let `y`, `y'` be points fixed by `F` and `F'` with
`y' ≫ p = e ≫ y`. Then the local operators of the identity correspondence at `y` and at `y'`
are conjugate on the scalar extensions of the inverse limits of the stalks. -/
theorem exists_localOperator_conj (K : Type u) [Field K] [Algebra 𝒪 K]
    {p : X' ⟶ X} {F : X ⟶ X} {F' : X' ⟶ X'} (hf : F' ≫ p = p ≫ F)
    {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} {S' : ℕᵒᵖ ⥤ ModuleSheaf X' 𝒪}
    (φ : S ⋙ I[F] ⟶ S) (φ' : S' ⋙ I[F'] ⟶ S') (Ψ : S ⋙ I[p] ≅ S')
    (hΨ : Functor.whiskerRight Ψ.hom I[F'] ≫ φ' = frobeniusCoefficientPullback hf φ ≫ Ψ.hom)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] (e : Spec (.of Ω') ≅ Spec (.of Ω))
    {y : Spec (.of Ω) ⟶ X} {y' : Spec (.of Ω') ⟶ X'} (hy : y' ≫ p = e.hom ≫ y)
    (h : y ≫ 𝟙 X = (y ≫ 𝟙 X) ≫ F) (h' : y' ≫ 𝟙 X' = (y' ≫ 𝟙 X') ≫ F') :
    ∃ eK : lambdaSpace K (((S ⋙ I[𝟙 X]) ⋙ I[y]) ⋙ sections (Spec (.of Ω)) 𝒪) ≃ₗ[K]
        lambdaSpace K (((S' ⋙ I[𝟙 X']) ⋙ I[y']) ⋙ sections (Spec (.of Ω')) 𝒪),
      eK.toLinearMap ∘ₗ (limMap (localOperator φ (𝟙 (S ⋙ I[𝟙 X])) y h)).hom.baseChange K =
        (limMap (localOperator φ' (𝟙 (S' ⋙ I[𝟙 X'])) y' h')).hom.baseChange K ∘ₗ
          eK.toLinearMap := by
  have ha : 𝟙 X' ≫ p = p ≫ 𝟙 X := by rw [Category.id_comp, Category.comp_id]
  have ht : (𝟙 X' ≫ F') ≫ p = p ≫ (𝟙 X ≫ F) := by
    rw [Category.id_comp, Category.id_comp, hf]
  have hzt : y ≫ 𝟙 X = y ≫ (𝟙 X ≫ F) := h.trans (Category.assoc y (𝟙 X) F)
  have hz't : y' ≫ 𝟙 X' = y' ≫ (𝟙 X' ≫ F') := h'.trans (Category.assoc y' (𝟙 X') F')
  let v : S ⋙ I[𝟙 X] ⟶ S ⋙ I[𝟙 X] := 𝟙 _
  let P := agreementPointOperator (frobeniusTwistedCoefficient φ v) y hzt
  let pullback := Functor.whiskerRight (Functor.whiskerRight P I[e.hom])
    (sections (Spec (.of Ω')) 𝒪)
  -- the operator at `y'` for the pulled back system
  let T' := localOperator (frobeniusCoefficientPullback hf φ) (correspondenceCoefficient ha ha v)
    y' h'
  have hT' : T' = Functor.whiskerRight
      (agreementPointOperator (correspondenceCoefficient ha ht (frobeniusTwistedCoefficient φ v))
        y' hz't) (sections (Spec (.of Ω')) 𝒪) := by
    simp only [T']
    rw [localOperator_eq_agreementPointOperator _ _ _ h' hz't,
      ← frobeniusTwistedCoefficient_baseChange ha ha hf ht]
  have hT : localOperator φ v y h =
      Functor.whiskerRight P (sections (Spec (.of Ω)) 𝒪) :=
    localOperator_eq_agreementPointOperator _ _ _ h hzt
  -- first isomorphism: sections along `e`
  let E₁ := Functor.isoWhiskerLeft ((S ⋙ I[𝟙 X]) ⋙ I[y]) (sectionsPullbackIso (R := 𝒪) e) ≪≫
    (Functor.associator _ _ _).symm
  have h₁ : Functor.whiskerRight P (sections (Spec (.of Ω)) 𝒪) ≫ E₁.hom = E₁.hom ≫ pullback := by
    refine NatTrans.ext (funext fun n => ?_)
    simpa only [pullback, E₁, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.comp_map, Category.comp_id] using
      ((sectionsPullbackIso (R := 𝒪) e).hom.naturality (P.app n))
  -- second isomorphism: the agreement-point comparison
  let E₂ := Functor.isoWhiskerRight (agreementPointPullbackIso S ha hy)
    (sections (Spec (.of Ω')) 𝒪)
  have h₂ : T' ≫ E₂.hom = E₂.hom ≫ pullback := by
    rw [hT']
    simpa only [pullback, P, E₂, Functor.isoWhiskerRight_hom, ← Functor.whiskerRight_comp] using
      congrArg (fun t => Functor.whiskerRight t (sections (Spec (.of Ω')) 𝒪))
        (agreementPointOperator_baseChange ha ht hy hzt hz't (frobeniusTwistedCoefficient φ v))
  -- third isomorphism: the comparison of systems
  let E₃ := pointCoefficientSectionsIso (Ω := Ω') Ψ (𝟙 X') y'
  have h₃ : T' ≫ E₃.hom = E₃.hom ≫ localOperator φ' (𝟙 (S' ⋙ I[𝟙 X'])) y' h' := by
    apply localOperator_comp_pointCoefficientSectionsIso Ψ _ _ _ _ hΨ
    rw [correspondenceCoefficient_id]
    simp only [Category.comp_id, Category.id_comp]
  refine exists_linearEquiv_conj_of_intertwines K (E₁ ≪≫ E₂.symm ≪≫ E₃) _ _ ?_
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [hT, reassoc_of% h₁]
  have h₂' : pullback ≫ E₂.inv = E₂.inv ≫ T' := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₂', h₃]
  simp only [Category.assoc]

end Local

end Langlands.Geometry.EtaleFrobeniusOperatorTransport
