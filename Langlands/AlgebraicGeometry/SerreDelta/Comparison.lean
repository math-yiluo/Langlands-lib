import Langlands.AlgebraicGeometry.SerreDelta.Degree
import Langlands.AlgebraicGeometry.SerreDelta.Closure
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization

/-! # Comparison of normalization defects through a valuation ring -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.SerreDelta
open NormalizationModuli Scheme.IdealSheafData IsLocalRing

variable {K L F : Type u} [Field K] [Field L] [Field F] {X Y W Z T A : Scheme.{u}}

private theorem rank_le (y : Y ⟶ Spec (.of K)) {I H : Y.IdealSheafData}
    (e : I ≤ H) [IsFinite (I.subschemeι ≫ y)] [IsFinite (H.subschemeι ≫ y)]
    (a : Spec (.of K)) : (H.subschemeι ≫ y).finrank a ≤ (I.subschemeι ≫ y).finrank a := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ y)
  let i := Scheme.IdealSheafData.inclusion e
  let := FiniteEtale.coordinateAlgebra (I.subschemeι ≫ y)
  let := FiniteEtale.coordinateAlgebra (H.subschemeι ≫ y)
  have : Module.Finite K Γ(I.subscheme, ⊤) :=
    RingHom.Finite.comp (I.subschemeι ≫ y).finite_appTop (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2)
  have w : i ≫ I.subschemeι ≫ y = H.subschemeι ≫ y := inclusion_subschemeι_assoc e y
  let g : Γ(I.subscheme, ⊤) →ₐ[K] Γ(H.subscheme, ⊤) :=
    { i.appTop.hom with
      commutes' := fun r => by
        change i.appTop ((I.subschemeι ≫ y).appTop ((Scheme.ΓSpecIso (.of K)).inv r)) =
          (H.subschemeι ≫ y).appTop ((Scheme.ΓSpecIso (.of K)).inv r)
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, w] }
  rw [FiniteEtale.homFinrank_eq_coordinateFinrank, FiniteEtale.homFinrank_eq_coordinateFinrank]
  exact LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap)
    (i.app_surjective ⊤ (isAffineOpen_top _))

private theorem rank_change {S : Scheme.{u}} {f : X ⟶ S} {a : Y ⟶ X} {p : Y ⟶ T} {b : T ⟶ S}
    (sq : IsPullback a p f b) (J : X.IdealSheafData)
    [IsFinite (J.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)] (t : T) :
    ((J.comap a).subschemeι ≫ p).finrank t = (J.subschemeι ≫ f).finrank (b t) :=
  Scheme.Hom.finrank_of_isPullback _ _ _ _ ((J.isPullback_comap a).flip.paste_vert sq) t

private theorem rank_constant {S : Scheme.{u}} [IsAffine S] [IsIntegral S]
    (f : X ⟶ S) [IsFinite f] [Flat f] (s t : S) : f.finrank s = f.finrank t :=
  (nativeFiniteFlatRankComparison.1 _ _ f s).trans (nativeFiniteFlatRankComparison.1 _ _ f t).symm

/-- On a common extension of the special field, a smooth bounded normalization is
maximal among all numerators for the same divisor. -/
private theorem special_le {p : Y ⟶ Spec (.of L)} {η : W ⟶ Y}
    {B H : Y.IdealSheafData} (hB : IsFiniteRelativeDivisor p B)
    (hη : IsBoundedMap η B H) [Smooth (η ≫ p)]
    {a : T ⟶ Y} {f : T ⟶ Spec (.of F)} {s : Spec (.of F) ⟶ Spec (.of L)}
    (sq : IsPullback a f p s) {G : T.IdealSheafData}
    (hG : IsNumeratorIdeal (B.comap a) G) (t : Spec (.of F)) :
    (H.subschemeι ≫ p).finrank (s t) ≤ (G.subschemeι ≫ f).finrank t := by
  have := hB.finite_of_le hη.le
  have sq' := IsPullback.of_hasPullback η a
  have h := hη.baseChange sq sq'
  have : Smooth (pullback.snd η a ≫ f) :=
    MorphismProperty.of_isPullback (P := @Smooth) (sq'.paste_vert sq) inferInstance
  have hr := isRegular_of_smooth_over_field (pullback.snd η a ≫ f)
  have := isNormal_of_isRegular _ hr
  have := isLocallyNoetherian_of_isRegular hr
  have hB' := hB.baseChange sq
  have := hB'.finite_of_le hG.2.1
  have := hB'.finite_of_le h.le
  rw [← rank_change sq H t]
  exact rank_le f (maximal h hG) t

private theorem compare_bridge {V : ValuationSubring K} {p : X ⟶ Spec (.of V)}
    {g : Y ⟶ Spec (.of K)} {b : Z ⟶ Spec (.of L)} {f : T ⟶ Spec (.of F)}
    {i : Y ⟶ X} {j : T ⟶ X} {l : T ⟶ Z}
    {r : Spec (.of F) ⟶ Spec (.of V)} {s : Spec (.of F) ⟶ Spec (.of L)}
    (sqK : IsPullback i g p (Spec.algebraMap V K)) (sqF : IsPullback j f p r)
    (sqL : IsPullback l f b s) {J : X.IdealSheafData} {B : Z.IdealSheafData}
    (hJ : IsFiniteRelativeDivisor p J) (hB : IsFiniteRelativeDivisor b B)
    (e : J.comap j = B.comap l) {I : Y.IdealSheafData} {H : Z.IdealSheafData}
    {U : Scheme.{u}} {ξ : U ⟶ Y} {η : W ⟶ Z} [IsFinite ξ] [IsFinite η] [Smooth (η ≫ b)]
    (hξ : IsBoundedMap ξ (J.comap i) I) (hη : IsBoundedMap η B H) :
    serreDelta g ξ ≤ serreDelta b η := by
  obtain ⟨D, hD, hd⟩ := extend_numerator sqK hJ hξ.isNumeratorIdeal
  have hK := hJ.baseChange sqK
  have := hK.2.1
  have := hK.finite_of_le hξ.le
  have := hB.2.1
  have := hB.finite_of_le hη.le
  have := hJ.2.1
  have := hJ.1.2
  have := hJ.finite_of_le hD.1.2.1
  have := hD.2.2
  let x := closedPoint K
  let z := closedPoint F
  have hg := degree_identity g hξ x
  have hb := degree_identity b hη (s z)
  have hG := (hD.baseChange sqF).1
  rw [e] at hG
  have hle := special_le hB hη sqL hG z
  rw [rank_change sqF D z] at hle
  rw [← hd, rank_change sqK D x, rank_change sqK J x,
    rank_constant (D.subschemeι ≫ p) _ (r z), rank_constant (J.subschemeι ≫ p) _ (r z),
    ← rank_change sqF J z, e, rank_change sqL B z] at hg
  omega

private theorem change_square (y : Y ⟶ A) {S : Scheme.{u}}
    {c : S ⟶ A} {a : T ⟶ A} {r : T ⟶ S} (e : r ≫ c = a) :
    ∃ i : pullback y a ⟶ pullback y c,
      IsPullback i (pullback.snd y a) (pullback.snd y c) r ∧
      i ≫ pullback.fst y c = pullback.fst y a := by
  let i : pullback y a ⟶ pullback y c := pullback.lift (pullback.fst y a)
    (pullback.snd y a ≫ r) (by rw [Category.assoc, e, pullback.condition])
  have hi : i ≫ pullback.fst y c = pullback.fst y a := pullback.lift_fst _ _ _
  refine ⟨i, IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback y c), hi⟩
  rw [hi, e]
  exact .of_hasPullback y a

/-- Compare two simultaneous normalizations over fields using a single finite
relative divisor that bounds all simultaneous normalizations. -/
theorem specialization_of_bound {y : Y ⟶ A} {J : Y.IdealSheafData}
    (hJ : IsFiniteRelativeDivisor y J) (hb : AdmitsBound y J)
    {a : Spec (.of K) ⟶ A} {b : Spec (.of L) ⟶ A}
    {ξ : Z ⟶ pullback y a} {η : W ⟶ pullback y b} [IsFinite ξ] [IsFinite η]
    (hξ : IsSimultaneousNormalization (pullback.snd y a) ξ)
    (hη : IsSimultaneousNormalization (pullback.snd y b) η)
    (h : a (closedPoint K) ⤳ b (closedPoint L)) :
    serreDelta (pullback.snd y a) ξ ≤ serreDelta (pullback.snd y b) η := by
  obtain ⟨V, c, hc, F, _, r, s, he⟩ := valuation_bridge h
  obtain ⟨i, sqK, hi⟩ := change_square y hc
  obtain ⟨j, sqF, hj⟩ := change_square y (show r ≫ c = r ≫ c from rfl)
  obtain ⟨l, sqL, hl⟩ := change_square y he.symm
  have hV := hJ.baseChange (.of_hasPullback y c)
  have hL := hJ.baseChange (.of_hasPullback y b)
  obtain ⟨I, hI, -⟩ := hb _ a ⟨Z, ξ, hξ⟩
  obtain ⟨H, hH, -⟩ := hb _ b ⟨W, η, hη⟩
  have := hη.2.2.2.1
  refine compare_bridge sqK sqF sqL hV hL ?_ (I := I) (H := H) ?_ hH
  · rw [← comap_comp, ← comap_comp, hj, hl]
  · rw [← comap_comp, hi]
    exact hI

end Langlands.AlgebraicGeometry.SerreDelta
