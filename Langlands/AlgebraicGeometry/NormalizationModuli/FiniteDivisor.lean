import Langlands.AlgebraicGeometry.NormalizationModuli.DiscriminantDivisor
import Langlands.AlgebraicGeometry.Picard.CartierIdealStalks
import Langlands.GroupScheme.IdentityJetBaseChange

/-! # Finite relative divisors on a cover and on parameter changes -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Picard Picard.PicardHilbertPiecesReduction Picard.RelativeEffectiveCartierLocus
open Langlands.GroupScheme.IdentityJet

variable {S X Y T X' Y' : Scheme.{u}} {f : X ⟶ S} {q : Y ⟶ X} {I : X.IdealSheafData}
  {g : T ⟶ S} {a : X' ⟶ X} {p : X' ⟶ T} {b : Y' ⟶ Y} {q' : Y' ⟶ X'}

/-- A relative effective Cartier divisor whose structure morphism is finite
and locally of finite presentation. -/
def IsFiniteRelativeDivisor (f : X ⟶ S) (I : X.IdealSheafData) : Prop :=
  IsRelativeEffectiveCartierIdeal f I ∧ IsFinite (I.subschemeι ≫ f) ∧
    LocallyOfFinitePresentation (I.subschemeι ≫ f)

lemma IsFiniteRelativeDivisor.baseChange (h : IsFiniteRelativeDivisor f I)
    (sq : IsPullback a p f g) : IsFiniteRelativeDivisor p (I.comap a) := by
  have H := (isPullback_comap a I).paste_vert sq
  exact ⟨(bc_comap RelativeEffectiveDivisorBaseChangeProof.relativeEffectiveDivisorBaseChange
      sq I h.1).choose,
    MorphismProperty.of_isPullback (P := @IsFinite) H h.2.1,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) H h.2.2⟩

lemma IsFiniteRelativeDivisor.cover (h : IsFiniteRelativeDivisor f I) (q : Y ⟶ X)
    [Flat q] [IsFinite q] [LocallyOfFinitePresentation q] :
    IsFiniteRelativeDivisor (q ≫ f) (I.comap q) := by
  refine ⟨(flat_comap q f I h.1).choose, ?_⟩
  have := h.2.1
  have := h.2.2
  rw [← I.comapIso_hom_fst q, Category.assoc, pullback.condition_assoc]
  exact ⟨inferInstance, inferInstance⟩

/-- Every positive thickening is finite flat and finitely presented over the base. -/
lemma IsDiscriminantDivisor.power [IsLocallyNoetherian S] (h : IsDiscriminantDivisor q f I)
    {n : ℕ} (hn : n ≠ 0) : IsFiniteRelativeDivisor f (I ^ n) := by
  obtain ⟨hc, hfin⟩ := h.2 n hn
  exact ⟨hc, hfin, inferInstance⟩

/-- The discriminant divisor of the base-changed cover, for any parameter change. -/
lemma IsDiscriminantDivisor.baseChange [IsLocallyNoetherian S] [IsFinite q]
    (h : IsDiscriminantDivisor q f I) (sq : IsPullback a p f g) (sq' : IsPullback b q' q a) :
    IsDiscriminantDivisor q' p (I.comap a) := by
  refine ⟨h.1.pullback sq', fun n hn => ?_⟩
  have H := (h.power hn).baseChange sq
  rw [idealSheaf_comap_pow] at H
  exact ⟨H.1, H.2.1⟩

/-- The thickened inverse image of the discriminant on the covering scheme
retains all three finiteness, flatness and presentation properties on every test. -/
lemma IsDiscriminantDivisor.onCover [IsLocallyNoetherian S] [LocallyOfFiniteType f]
    [IsFinite q] [Flat q] (h : IsDiscriminantDivisor q f I) {r : Y' ⟶ T}
    (sq : IsPullback b r (q ≫ f) g) {n : ℕ} (hn : n ≠ 0) :
    IsFiniteRelativeDivisor r (((I.comap q).comap b) ^ n) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  rw [← idealSheaf_comap_pow, ← idealSheaf_comap_pow]
  exact ((h.power hn).cover q).baseChange sq

open CartierIdealStalks

/-- On any affine chart a divisor of a local equation of an effective Cartier ideal
is regular, even if the chart is nonreduced. -/
lemma regular_of_le_span (h : IsEffectiveCartierIdeal I) (U : X.affineOpens) {d : Γ(X, U.1)}
    (hd : I.ideal U ≤ Ideal.span {d}) : IsLeftRegular d := by
  intro x y hxy
  change d * x = d * y at hxy
  apply TopCat.Presheaf.section_ext X.sheaf U.1 x y
  intro z hz
  obtain ⟨V, hzV, s, hs, hreg⟩ := hasLocalEquation_of_isEffectiveCartierIdeal h z
  have hr := isSMulRegular_map_of_flat _ (flat_germ z V.2 hzV) hreg
  have hm : (X.presheaf.germ V.1 z hzV).hom s ∈
      Ideal.span {(X.presheaf.germ U.1 z hz).hom d} := by
    have hl := Ideal.map_mono (f := (X.presheaf.germ U.1 z hz).hom) hd
    rw [← stalkIdeal_eq I z U hz, stalkIdeal_eq I z V hzV, hs, Ideal.map_span,
      Set.image_singleton, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem] at hl
    exact hl
  have he := congrArg (X.presheaf.germ U.1 z hz).hom hxy
  rw [map_mul, map_mul] at he
  exact Langlands.CommutativeAlgebra.CartierLocusDescent.isSMulRegular_of_mem_span hm hr he

end Langlands.AlgebraicGeometry.NormalizationModuli
