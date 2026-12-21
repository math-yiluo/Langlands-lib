import Langlands.AlgebraicGeometry.FibrewiseDefectSpecialization.Injection

/-! # Comparing a bounded model with a fibre normalization -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.DefectSpecialization
open NormalizationModuli Defect Scheme.IdealSheafData

variable {R K : Type u} [CommRing R] [Field K] {Y Z T W P : Scheme.{u}}
  {y : Y ⟶ Spec (.of R)} {ξ : Z ⟶ Y} {η : W ⟶ T} {v : T ⟶ Spec (.of K)}
  {φ : CommRingCat.of R ⟶ CommRingCat.of K} {u : T ⟶ Y}
  {I J : Y.IdealSheafData} {H : T.IdealSheafData}

private lemma square_equiv [IsFinite ξ] [IsFinite ((NormalizationQuotient.supportIdeal ξ).subschemeι ≫ y)]
    (sq : IsPullback u v y (Spec.map φ)) {p : P ⟶ Z} {δ : P ⟶ T} (sp : IsPullback p δ ξ u) :
    letI := φ.hom.toAlgebra
    ∃ e : K ⊗[R] Sections y ξ ≃ₗ[K] Sections v δ,
      ∀ x, e (1 ⊗ₜ[R] x) = pull sp.w x := by
  let := φ.hom.toAlgebra
  let t := Spec.map φ
  obtain ⟨E, hE⟩ := sections_equiv y ξ K φ
  have h := sp.paste_vert sq
  have e : h.isoPullback.hom ≫ normalizationBaseChange y ξ t = δ ≫ sq.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← fst_comp_eq_normalizationBaseChange_comp_fst,
        ← Category.assoc, h.isoPullback_hom_fst, Category.assoc, sq.isoPullback_hom_fst, sp.w]
    · have he : normalizationBaseChange y ξ t ≫ pullback.snd y t = pullback.snd (ξ ≫ y) t := by
        simp [normalizationBaseChange]
      rw [Category.assoc, he, h.isoPullback_hom_snd, Category.assoc, sq.isoPullback_hom_snd]
  let l := linear e sq.isoPullback_hom_snd
  refine ⟨E ≪≫ₗ LinearEquiv.ofBijective l (bijective_pull e), fun x => ?_⟩
  change pull e (E (1 ⊗ₜ[R] x)) = _
  rw [hE, pull_comp]
  congr 1
  all_goals simp only [IsPullback.isoPullback_hom_fst]

private lemma include_sections [IsFinite η] [IsSchemeTheoreticallyDominant η]
    [IsLocallyNoetherian W] [IsNormal W] {δ : P ⟶ T} [IsFinite δ]
    {B D : T.IdealSheafData} (hd : IsBoundedMap δ B D) (hη : IsBoundedMap η B H) :
    ∃ (l : W ⟶ P) (hl : l ≫ δ = η ≫ 𝟙 T),
      Function.Injective (pull hl) ∧ (D = H → Function.Surjective (pull hl)) := by
  have hle := SerreDelta.maximal hη hd.isNumeratorIdeal
  obtain ⟨l, hl, hu⟩ := (hd.existsUnique_lift hη.cartier_comap).mpr
    ((comap_mono η hle).trans hη.comap_eq.le)
  have hl' : l ≫ δ = η ≫ 𝟙 T := hl.trans (Category.comp_id η).symm
  refine ⟨l, hl', injective_pull hd hl', ?_⟩
  rintro rfl
  obtain ⟨i, hi, -⟩ := hη.existsUnique_iso hd
  have : IsIso l := by rw [← hu i.hom hi]; infer_instance
  exact (bijective_pull hl').2

lemma compare_sections [IsFinite ξ] [IsProper y] [IsFinite η] [IsSchemeTheoreticallyDominant η]
    [IsLocallyNoetherian W] [IsNormal W] (sq : IsPullback u v y (Spec.map φ))
    (hJ : IsFiniteRelativeDivisor y J) (hI : IsFlatNumeratorIdeal y J I)
    (h : IsBoundedMap ξ J I) (hη : IsBoundedMap η (J.comap u) H) :
    letI := φ.hom.toAlgebra
    ∃ e : K ⊗[R] Sections y ξ →ₗ[K] Sections v η,
      Function.Injective e ∧ (I.comap u = H → Function.Surjective e) ∧
      ∃ (p : W ⟶ Z) (hp : p ≫ ξ = η ≫ u), ∀ x, e (1 ⊗ₜ[R] x) = pull hp x := by
  let := φ.hom.toAlgebra
  have := finite_support hJ h
  have := hI.2.1
  have := hI.2.2
  have sp := IsPullback.of_hasPullback ξ u
  have hd := h.baseChange sq sp
  obtain ⟨l, hl, hi, hs⟩ := include_sections hd hη
  obtain ⟨E, hE⟩ := square_equiv sq sp
  let a := linear hl (Category.id_comp v)
  let p := l ≫ pullback.fst ξ u
  have hp : p ≫ ξ = η ≫ u := by
    unfold p
    rw [Category.assoc, sp.w, ← Category.assoc, hl, Category.assoc, Category.id_comp]
  refine ⟨a.comp E.toLinearMap, hi.comp E.injective, fun e => (hs e).comp E.surjective,
    p, hp, fun x => ?_⟩
  change pull hl (E (1 ⊗ₜ[R] x)) = _
  rw [hE, pull_comp]

lemma lift_action (h : IsBoundedMap ξ J I) {a : Y ⟶ Y} (ha : J.comap a = J)
    (hi : I.comap a ≤ I) : ∃ b : Z ⟶ Z, b ≫ ξ = ξ ≫ a := by
  have hc : Picard.IsEffectiveCartierIdeal (J.comap (ξ ≫ a)) := by
    rw [comap_comp, ha]
    exact h.cartier_comap
  apply ((h.existsUnique_lift hc).mpr _).exists
  rw [comap_comp, comap_comp, ha]
  exact (comap_mono ξ hi).trans h.comap_eq.le

lemma compare_action (h : IsBoundedMap ξ J I) (hη : IsBoundedMap η (J.comap u) H)
    {p : W ⟶ Z} (hp : p ≫ ξ = η ≫ u) {a : Y ⟶ Y} {b : Z ⟶ Z} {c : T ⟶ T} {d : W ⟶ W}
    (hb : b ≫ ξ = ξ ≫ a) (hd : d ≫ η = η ≫ c) (ha : J.comap a = J)
    (hc : c ≫ u = u ≫ a) : p ≫ b = d ≫ p := by
  have hk : Picard.IsEffectiveCartierIdeal (J.comap (η ≫ u ≫ a)) := by
    rw [comap_comp, comap_comp, ha]
    exact hη.cartier_comap
  apply h.lift_unique hk
  · rw [Category.assoc, hb, ← Category.assoc, hp, Category.assoc]
  · rw [Category.assoc, hp, ← Category.assoc, hd, Category.assoc, hc]

section Generic
variable [IsDomain R] [Algebra R K] [IsFractionRing R K]

private theorem dense_generic (R K : Type u) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] : IsSchemeTheoreticallyDominant (Spec.algebraMap R K) := by
  let t := Spec.algebraMap R K
  have hi : Function.Injective t.appTop := by
    let e := Scheme.ΓSpecIso (CommRingCat.of R)
    let j := Scheme.ΓSpecIso (CommRingCat.of K)
    have hi : Function.Injective (e.inv ≫ t.appTop) := by
      rw [show e.inv ≫ t.appTop = CommRingCat.ofHom (algebraMap R K) ≫ j.inv from
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R K))).symm]
      exact (ConcreteCategory.bijective_of_isIso j.inv).1.comp (IsFractionRing.injective R K)
    exact Function.Injective.of_comp_right hi (ConcreteCategory.bijective_of_isIso e.inv).2
  refine ⟨Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  simpa [t.ker_apply ⟨⊤, isAffineOpen_top _⟩, ← RingHom.injective_iff_ker_eq_bot] using hi


private theorem map_generic {p : Y ⟶ Spec (CommRingCat.of R)}
    {q : T ⟶ Spec (CommRingCat.of K)} {i : T ⟶ Y}
    (sq : IsPullback i q p (Spec.algebraMap R K)) (L : Y.IdealSheafData)
    [Flat (L.subschemeι ≫ p)] : (L.comap i).map i = L := by
  have hs := L.isPullback_comap i
  have hd := dense_generic R K
  have hr := IsSchemeTheoreticallyDominant.of_isPullback (hs.flip.paste_vert sq).flip
  rw [Scheme.IdealSheafData.map, hs.w, Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot, map_bot, ker_subschemeι]

lemma stable_numerator [IsLocallyNoetherian W] [IsNormal W]
    (sq : IsPullback u v y (Spec.algebraMap R K)) (hI : IsFlatNumeratorIdeal y J I)
    (hη : IsBoundedMap η (J.comap u) (I.comap u))
    {a : Y ⟶ Y} {c : T ⟶ T} (ha : J.comap a = J) (hc : c ≫ u = u ≫ a) :
    I.comap a ≤ I := by
  have := hI.2.2
  refine le_trans ?_ (map_generic sq I).le
  rw [le_map_iff_comap_le, ← comap_comp, ← hc, comap_comp]
  apply SerreDelta.maximal hη
  have he : (J.comap u).comap c = J.comap u := by rw [← comap_comp, hc, comap_comp, ha]
  have hl := comap_mono c hη.le
  dsimp only at hl
  rw [he] at hl
  refine ⟨hη.cartier, hl, ?_⟩
  rw [← comap_pow, hη.sq, comap_mul, he]

end Generic

end Langlands.AlgebraicGeometry.DefectSpecialization
