import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedDeckEvaluation
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.BaseChange

/-!
# Deck endomorphisms and base change of condensed pushforwards

For a morphism of schemes `f : X ⟶ Y`, an endomorphism `σ` of `X` over `Y` defines the regular deck
endomorphism of `f_* Λ_X` (`AlgebraicGeometry.ProEtale.CondensedRing.regularDeckEnd`), the
pushforward of the regular module object of the pulled-back coefficient ring `Λ_X`. This module
proves that deck endomorphisms commute with the base change morphism
`g^* f_* ⟶ f'_* g'^*` of a commutative square, first for adjunctions in the abstract and then for
the pullback and pushforward of module objects on the pro-étale site.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj


/-- Abstract form of the adjoint of a deck endomorphism of a pushforward. -/
theorem CategoryTheory.Adjunction.map_homEquiv_conjugate_comp_counit
    {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ D} {I : D ⥤ D}
    (af : F ⊣ G) (ag : H ⊣ I) (θ : F ≅ F ⋙ H) {M M' : D} (η : H.obj M ⟶ M') :
    F.map (G.map (ag.homEquiv _ _ η) ≫
      (conjugateIsoEquiv (af.comp ag) af θ).hom.app M') ≫ af.counit.app M' =
    θ.hom.app (G.obj M) ≫ H.map (af.counit.app M) ≫ η := by
  have h := CategoryTheory.homEquiv_comp_conjugateEquiv_app
    (af.comp ag) af θ.hom (H.map (af.counit.app M) ≫ η)
  rw [Adjunction.comp_homEquiv] at h
  change af.homEquiv _ _ (ag.homEquiv _ _ (H.map (af.counit.app M) ≫ η)) ≫
      (conjugateEquiv (af.comp ag) af θ.hom).app M' =
    af.homEquiv _ _ (θ.hom.app _ ≫ H.map (af.counit.app M) ≫ η) at h
  rw [ag.homEquiv_naturality_left, af.homEquiv_naturality_right] at h
  have hc : af.homEquiv _ _ (af.counit.app M) = 𝟙 _ := by
    rw [Adjunction.homEquiv_unit]
    exact af.right_triangle_components M
  rw [hc, Category.id_comp] at h
  simp only [Functor.id_obj] at h
  calc
    _ = (af.homEquiv _ _).symm
        (G.map (ag.homEquiv _ _ η) ≫
          (conjugateEquiv (af.comp ag) af θ.hom).app M') :=
      (af.homEquiv_counit _ _ _).symm
    _ = _ := by rw [h, Equiv.symm_apply_apply]

/-- Abstract form of the compatibility of deck endomorphisms with base change. -/
theorem CategoryTheory.Adjunction.deck_baseChange {A B A' B' : Type*} [Category A] [Category B]
    [Category A'] [Category B'] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G)
    {F' : B' ⥤ A'} {G' : A' ⥤ B'} (adj' : F' ⊣ G')
    {gs : B ⥤ B'} {gs' : A ⥤ A'} (ρ : gs ⋙ F' ≅ F ⋙ gs')
    {S : A ⥤ A} {S' : A' ⥤ A'} (θ : F ≅ F ⋙ S) (θ' : F' ≅ F' ⋙ S')
    (κ : gs' ⋙ S' ≅ S ⋙ gs')
    (hcoh : ∀ N, θ'.hom.app (gs.obj N) ≫ S'.map (ρ.hom.app N) ≫ κ.hom.app (F.obj N) =
      ρ.hom.app N ≫ gs'.map (θ.hom.app N))
    {M : A} {M' : A'} (η : S.obj M ⟶ M) (η' : S'.obj M' ⟶ M') (φ : gs'.obj M ⟶ M')
    (hunit : S'.map φ ≫ η' = κ.hom.app M ≫ gs'.map η ≫ φ)
    (d : G.obj M ⟶ G.obj M)
    (hd : F.map d ≫ adj.counit.app M = θ.hom.app (G.obj M) ≫ S.map (adj.counit.app M) ≫ η)
    (d' : G'.obj M' ⟶ G'.obj M')
    (hd' : F'.map d' ≫ adj'.counit.app M' =
      θ'.hom.app (G'.obj M') ≫ S'.map (adj'.counit.app M') ≫ η')
    (bc : gs.obj (G.obj M) ⟶ G'.obj (gs'.obj M))
    (hbc : F'.map bc ≫ adj'.counit.app (gs'.obj M) =
      ρ.hom.app (G.obj M) ≫ gs'.map (adj.counit.app M)) :
    gs.map d ≫ bc ≫ G'.map φ = bc ≫ G'.map φ ≫ d' := by
  apply (adj'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hc : F'.map (G'.map φ) ≫ adj'.counit.app M' = adj'.counit.app (gs'.obj M) ≫ φ := by
    have := adj'.counit.naturality φ
    simpa only [Functor.comp_map, Functor.id_map] using this
  have hl : F'.map (gs.map d) ≫ F'.map bc ≫ F'.map (G'.map φ) ≫ adj'.counit.app M' =
      ρ.hom.app (G.obj M) ≫ gs'.map (θ.hom.app (G.obj M) ≫ S.map (adj.counit.app M) ≫ η) ≫
        φ := by
    rw [hc, reassoc_of% hbc]
    have hn := ρ.hom.naturality d
    simp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, ← gs'.map_comp_assoc, hd]
  have hr : F'.map bc ≫ F'.map (G'.map φ) ≫ F'.map d' ≫ adj'.counit.app M' =
      ρ.hom.app (G.obj M) ≫ gs'.map (θ.hom.app (G.obj M) ≫ S.map (adj.counit.app M) ≫ η) ≫
        φ := by
    rw [hd']
    have hn1 := θ'.hom.naturality (G'.map φ)
    have hn2 := θ'.hom.naturality bc
    simp only [Functor.comp_map] at hn1 hn2
    rw [reassoc_of% hn1, reassoc_of% hn2, ← S'.map_comp_assoc (F'.map (G'.map φ)),
      hc, S'.map_comp_assoc, ← S'.map_comp_assoc (F'.map bc), hbc, hunit]
    have hk := κ.hom.naturality (adj.counit.app M)
    simp only [Functor.comp_map] at hk
    rw [S'.map_comp_assoc, reassoc_of% hk, reassoc_of% (hcoh (G.obj M))]
    simp only [Functor.map_comp, Category.assoc]
  rw [hl, hr]

/-- The adjoint of an exchange morphism: `Lf' (exchangeRight θ)_K ≫ ε'_{G' K} = θ_{Rf K} ≫ G' ε_K`. -/
theorem CategoryTheory.Adjunction.map_exchangeRight_app_comp_counit {A B A' B' : Type*}
    [Category A] [Category B] [Category A'] [Category B'] {Lf : B ⥤ A} {Rf : A ⥤ B}
    {Lf' : B' ⥤ A'} {Rf' : A' ⥤ B'} {G : B ⥤ B'} {G' : A ⥤ A'} (af : Lf ⊣ Rf)
    (af' : Lf' ⊣ Rf') (θ : G ⋙ Lf' ≅ Lf ⋙ G') (K : A) :
    Lf'.map ((Adjunction.exchangeRight af af' θ).app K) ≫ af'.counit.app (G'.obj K) =
      θ.hom.app (Rf.obj K) ≫ G'.map (af.counit.app K) := by
  rw [Adjunction.exchangeRight_app]
  have h := af'.counit.naturality (θ.hom.app (Rf.obj K) ≫ G'.map (af.counit.app K))
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj,
    Functor.map_comp, Category.assoc] at h
  simp only [Functor.map_comp, Category.assoc]
  rw [h]
  simp

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The adjoint of a regular deck endomorphism: `f^* (deck_g) ≫ ε_f` is the restriction of the
pushforward to the sheet `g`, followed by the unit comparison of `g^*`. -/
theorem upperStar_map_regularDeckEnd_comp_counit {X Y : Scheme.{u}} (f : X ⟶ Y) (g : X ⟶ X)
    (hg : g ≫ f = f) :
    (upperStar Λ f).map (regularDeckEnd Λ f g hg).asHom ≫
      (upperStarLowerStarAdjunction Λ f).counit.app (Mod.regular (condensedRingObj Λ X)) =
    stalkLowerStarProj Λ hg (Mod.regular (condensedRingObj Λ X)) ≫
      (Functor.Monoidal.εIso (upperStar Λ g)).inv := by
  let af := upperStarLowerStarAdjunction Λ f
  let ag := upperStarLowerStarAdjunction Λ g
  let ac := af.comp ag
  let θ : upperStar Λ f ≅ upperStar Λ f ⋙ upperStar Λ g :=
    upperStarCongr Λ hg.symm ≪≫ upperStarComp Λ g f
  have hθ : conjugateIsoEquiv ac af θ = lowerStarComp Λ g f ≪≫ lowerStarCongr Λ hg := by
    dsimp only [θ]
    rw [conjugateIsoEquiv_trans _ (upperStarLowerStarAdjunction Λ (g ≫ f)) _,
      conjugateIsoEquiv_upperStarComp, conjugateIsoEquiv_upperStarCongr,
      lowerStarCongr_symm]
  have h := CategoryTheory.Adjunction.map_homEquiv_conjugate_comp_counit af ag θ
    (M := Mod.regular (condensedRingObj Λ X)) (M' := 𝟙_ _)
    (Functor.Monoidal.εIso (upperStar Λ g)).inv
  rw [hθ] at h
  simp only [af, ag, θ, Iso.trans_hom, NatTrans.comp_app, Category.assoc] at h
  rw [stalkLowerStarProj_eq]
  simp only [Category.assoc]
  exact h

theorem upperStarCongr_hom_app_regular_comp_εIso_inv {S T : Scheme.{u}} {a b : S ⟶ T}
    (e : a = b) :
    (upperStarCongr Λ e).hom.app (Mod.regular (condensedRingObj Λ T)) ≫
        (Functor.Monoidal.εIso (upperStar Λ b)).inv =
      (Functor.Monoidal.εIso (upperStar Λ a)).inv := by
  subst e
  rw [upperStarCongr_self, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

/-- `upperStarComp_hom_app_unit`, stated at the regular module. -/
theorem upperStarComp_hom_app_regular_unit {S T U : Scheme.{u}} (a : S ⟶ T) (b : T ⟶ U) :
    (upperStarComp Λ a b).hom.app (Mod.regular (condensedRingObj Λ U)) ≫
        (upperStar Λ a).map (Functor.Monoidal.εIso (upperStar Λ b)).inv ≫
        (Functor.Monoidal.εIso (upperStar Λ a)).inv =
      (Functor.Monoidal.εIso (upperStar Λ (a ≫ b))).inv :=
  upperStarComp_hom_app_unit Λ a b

/-- The pseudofunctoriality coherence between the deck comparisons and the square comparisons,
in components. The two composites of composition and transport isomorphisms are compared through
the same transport `P`, so that the final comparison is syntactic. -/
theorem upperStar_deck_square_coherence_flat {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' f' f g) {σ : X ⟶ X}
    (hσ : σ ≫ f = f) {σ' : X' ⟶ X'} (hσ' : σ' ≫ f' = f') (sq' : CommSq g' σ' σ g')
    (N : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    (upperStarCongr Λ hσ'.symm).hom.app ((upperStar Λ g).obj N) ≫
        (upperStarComp Λ σ' f').hom.app ((upperStar Λ g).obj N) ≫
        (upperStar Λ σ').map ((upperStarComp Λ f' g).inv.app N) ≫
        (upperStar Λ σ').map ((upperStarCongr Λ sq.w.symm).hom.app N) ≫
        (upperStar Λ σ').map ((upperStarComp Λ g' f).hom.app N) ≫
        (upperStarComp Λ σ' g').inv.app ((upperStar Λ f).obj N) ≫
        (upperStarCongr Λ sq'.w.symm).hom.app ((upperStar Λ f).obj N) ≫
        (upperStarComp Λ g' σ).hom.app ((upperStar Λ f).obj N) =
      (upperStarComp Λ f' g).inv.app N ≫ (upperStarCongr Λ sq.w.symm).hom.app N ≫
        (upperStarComp Λ g' f).hom.app N ≫
        (upperStar Λ g').map ((upperStarCongr Λ hσ.symm).hom.app N) ≫
        (upperStar Λ g').map ((upperStarComp Λ σ f).hom.app N) := by
  have P : f' ≫ g = g' ≫ σ ≫ f := by rw [← sq.w, hσ]
  rw [← cancel_epi ((upperStarComp Λ f' g).hom.app N), Iso.hom_inv_id_app_assoc]
  have hL : (upperStarComp Λ f' g).hom.app N ≫
      (upperStarCongr Λ hσ'.symm).hom.app ((upperStar Λ g).obj N) ≫
        (upperStarComp Λ σ' f').hom.app ((upperStar Λ g).obj N) ≫
        (upperStar Λ σ').map ((upperStarComp Λ f' g).inv.app N) ≫
        (upperStar Λ σ').map ((upperStarCongr Λ sq.w.symm).hom.app N) ≫
        (upperStar Λ σ').map ((upperStarComp Λ g' f).hom.app N) ≫
        (upperStarComp Λ σ' g').inv.app ((upperStar Λ f).obj N) ≫
        (upperStarCongr Λ sq'.w.symm).hom.app ((upperStar Λ f).obj N) ≫
        (upperStarComp Λ g' σ).hom.app ((upperStar Λ f).obj N) =
      (upperStarCongr Λ P).hom.app N ≫ (upperStarComp Λ g' (σ ≫ f)).hom.app N ≫
        (upperStar Λ g').map ((upperStarComp Λ σ f).hom.app N) := by
    rewrite [upperStarComp_hom_app_upperStarCongr_hom_app_assoc,
      upperStarComp_hom_app_comp_upperStarComp_hom_app_assoc,
      Functor.map_hom_app_comp_map_inv_app_assoc,
      upperStarComp_hom_app_map_upperStarCongr_hom_app_assoc,
      upperStarComp_hom_app_comp_map_upperStarComp_hom_app_assoc,
      Iso.hom_inv_id_app_assoc,
      upperStarComp_hom_app_upperStarCongr_hom_app_assoc,
      upperStarComp_hom_app_comp_upperStarComp_hom_app,
      upperStarCongr_hom_app_trans_assoc, upperStarCongr_hom_app_trans_assoc,
      upperStarCongr_hom_app_trans_assoc, upperStarCongr_hom_app_trans_assoc,
      upperStarCongr_hom_app_trans_assoc]
    conv_lhs => rw [upperStarCongr_proof_irrel Λ _ P]
  have hR : (upperStarCongr Λ sq.w.symm).hom.app N ≫ (upperStarComp Λ g' f).hom.app N ≫
        (upperStar Λ g').map ((upperStarCongr Λ hσ.symm).hom.app N) ≫
        (upperStar Λ g').map ((upperStarComp Λ σ f).hom.app N) =
      (upperStarCongr Λ P).hom.app N ≫ (upperStarComp Λ g' (σ ≫ f)).hom.app N ≫
        (upperStar Λ g').map ((upperStarComp Λ σ f).hom.app N) := by
    rewrite [upperStarComp_hom_app_map_upperStarCongr_hom_app_assoc,
      upperStarCongr_hom_app_trans_assoc]
    conv_lhs => rw [upperStarCongr_proof_irrel Λ _ P]
  exact hL.trans hR.symm

/-- The pseudofunctoriality coherence between the deck comparisons and the square comparisons. -/
theorem upperStar_deck_square_coherence {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' f' f g) {σ : X ⟶ X} (hσ : σ ≫ f = f)
    {σ' : X' ⟶ X'} (hσ' : σ' ≫ f' = f') (sq' : CommSq g' σ' σ g')
    (N : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    (upperStarCongr Λ hσ'.symm ≪≫ upperStarComp Λ σ' f').hom.app ((upperStar Λ g).obj N) ≫
        (upperStar Λ σ').map ((upperStarSquareComparison Λ sq).hom.app N) ≫
        (upperStarSquareComparison Λ sq').hom.app ((upperStar Λ f).obj N) =
      (upperStarSquareComparison Λ sq).hom.app N ≫
        (upperStar Λ g').map ((upperStarCongr Λ hσ.symm ≪≫ upperStarComp Λ σ f).hom.app N) := by
  rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    upperStarSquareComparison_hom_app, upperStarSquareComparison_hom_app, Functor.map_comp,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  exact upperStar_deck_square_coherence_flat Λ sq hσ hσ' sq' N

variable {Λ} in
/-- **Deck endomorphisms commute with base change.** For a commutative square
`g' ≫ f = f' ≫ g`, an endomorphism `σ` of `X` over `Y` and an endomorphism `σ'` of `X'` over `Y'`
with `σ' ≫ g' = g' ≫ σ`, let `d` be an endomorphism of `f_* Λ_X` whose adjoint is the restriction
to the sheet `σ` followed by the unit comparison of `σ^*` (for instance the regular deck
endomorphism, `upperStar_map_regularDeckEnd_comp_counit`). Then the base change morphism
`g^* f_* Λ_X ⟶ f'_* g'^* Λ_X ≅ f'_* Λ_{X'}` intertwines `g^* d` with the regular deck
endomorphism of `f'_* Λ_{X'}` defined by `σ'`. -/
theorem deckEnd_lowerStarBaseChange {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' f' f g) (σ : X ⟶ X) (hσ : σ ≫ f = f)
    (σ' : X' ⟶ X') (hσ' : σ' ≫ f' = f') (hκ : σ' ≫ g' = g' ≫ σ)
    (d : (lowerStar Λ f).obj (Mod.regular (condensedRingObj Λ X)) ⟶
      (lowerStar Λ f).obj (Mod.regular (condensedRingObj Λ X)))
    (hd : (upperStar Λ f).map d ≫
        (upperStarLowerStarAdjunction Λ f).counit.app (Mod.regular (condensedRingObj Λ X)) =
      stalkLowerStarProj Λ hσ (Mod.regular (condensedRingObj Λ X)) ≫
        (Functor.Monoidal.εIso (upperStar Λ σ)).inv) :
    (upperStar Λ g).map d ≫
        (lowerStarBaseChange Λ sq).app (Mod.regular (condensedRingObj Λ X)) ≫
        (lowerStar Λ f').map (Functor.Monoidal.εIso (upperStar Λ g')).inv =
      (lowerStarBaseChange Λ sq).app (Mod.regular (condensedRingObj Λ X)) ≫
        (lowerStar Λ f').map (Functor.Monoidal.εIso (upperStar Λ g')).inv ≫
        (regularDeckEnd Λ f' σ' hσ').asHom := by
  refine CategoryTheory.Adjunction.deck_baseChange (upperStarLowerStarAdjunction Λ f)
    (upperStarLowerStarAdjunction Λ f') (upperStarSquareComparison Λ sq)
    (upperStarCongr Λ hσ.symm ≪≫ upperStarComp Λ σ f)
    (upperStarCongr Λ hσ'.symm ≪≫ upperStarComp Λ σ' f')
    (upperStarSquareComparison Λ (CommSq.mk hκ.symm))
    ?_ (M := Mod.regular (condensedRingObj Λ X)) (M' := Mod.regular (condensedRingObj Λ X'))
    (Functor.Monoidal.εIso (upperStar Λ σ)).inv (Functor.Monoidal.εIso (upperStar Λ σ')).inv
    (Functor.Monoidal.εIso (upperStar Λ g')).inv ?_ _ ?_ _ ?_ _ ?_
  · exact upperStar_deck_square_coherence Λ sq hσ hσ' (CommSq.mk hκ.symm)
  · rw [← cancel_epi ((upperStarComp Λ σ' g').hom.app (Mod.regular (condensedRingObj Λ X))),
      upperStarComp_hom_app_regular_unit, upperStarSquareComparison_hom_app, Category.assoc,
      Category.assoc, Iso.hom_inv_id_app_assoc, upperStarComp_hom_app_regular_unit,
      upperStarCongr_hom_app_regular_comp_εIso_inv]
  · rw [hd, stalkLowerStarProj_eq, Iso.trans_hom, NatTrans.comp_app]
    simp only [Category.assoc]
  · rw [upperStar_map_regularDeckEnd_comp_counit, stalkLowerStarProj_eq, Iso.trans_hom,
      NatTrans.comp_app]
    simp only [Category.assoc]
  · rw [lowerStarBaseChange_eq]
    exact CategoryTheory.Adjunction.map_exchangeRight_app_comp_counit _ _ _ _

variable {Λ} in
/-- **Deck endomorphisms commute with base change**, for the regular deck endomorphism of `σ`. -/
theorem regularDeckEnd_lowerStarBaseChange {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' f' f g) (σ : X ⟶ X) (hσ : σ ≫ f = f)
    (σ' : X' ⟶ X') (hσ' : σ' ≫ f' = f') (hκ : σ' ≫ g' = g' ≫ σ) :
    (upperStar Λ g).map (regularDeckEnd Λ f σ hσ).asHom ≫
        (lowerStarBaseChange Λ sq).app (Mod.regular (condensedRingObj Λ X)) ≫
        (lowerStar Λ f').map (Functor.Monoidal.εIso (upperStar Λ g')).inv =
      (lowerStarBaseChange Λ sq).app (Mod.regular (condensedRingObj Λ X)) ≫
        (lowerStar Λ f').map (Functor.Monoidal.εIso (upperStar Λ g')).inv ≫
        (regularDeckEnd Λ f' σ' hσ').asHom :=
  deckEnd_lowerStarBaseChange sq σ hσ σ' hσ' hκ _ (upperStar_map_regularDeckEnd_comp_counit Λ f σ hσ)

end AlgebraicGeometry.ProEtale.CondensedRing
