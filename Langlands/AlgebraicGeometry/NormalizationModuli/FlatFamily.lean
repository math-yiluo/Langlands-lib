import Langlands.AlgebraicGeometry.NormalizationModuli.Blowup
import Langlands.AlgebraicGeometry.NormalizationModuli.FlatAlgebra

/-! # Flat families of numerator ideals -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Picard Picard.RelativeEffectiveCartierLocus Picard.PicardHilbertPiecesReduction
open Scheme.IdealSheafData

variable {S T X Z X' Z' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {a : X' ⟶ X} {p : X' ⟶ T}
    {ξ : Z ⟶ X} {ξ' : Z' ⟶ X'} {b : Z' ⟶ Z} {J I : X.IdealSheafData}

/-- A family of numerator ideals for a relative denominator, with flat closed subscheme. -/
def IsFlatNumeratorIdeal (f : X ⟶ S) (J I : X.IdealSheafData) : Prop :=
  IsNumeratorIdeal J I ∧ Flat (J.subschemeι ≫ f) ∧ Flat (I.subschemeι ≫ f)

private lemma shrink (f : X ⟶ S) {x : X} {U : X.affineOpens} (hx : x ∈ U.1)
    {d : Γ(X, U.1)} (hd : J.ideal U = Ideal.span {d}) :
    ∃ (V : S.affineOpens) (W : X.affineOpens) (_ : x ∈ W.1) (_ : W.1 ≤ f ⁻¹ᵁ V.1)
      (i : W.1 ≤ U.1), J.ideal W = Ideal.span {(X.presheaf.map (homOfLE i).op).hom d} := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  obtain ⟨W, hW, hxW, hw⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := U.1 ⊓ f ⁻¹ᵁ V) ⟨hx, hxV⟩
  have i : W ≤ U.1 := le_trans hw inf_le_left
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, le_trans hw inf_le_right, i, ?_⟩
  rw [← J.map_ideal' (V := U) (homOfLE i).op, hd, Ideal.map_span, Set.image_singleton]

/-- The product defines a flat closed subscheme even before the quadratic
condition on the numerator is imposed. -/
theorem flat_product (h : IsRelativeEffectiveCartierIdeal f J) [Flat (I.subschemeι ≫ f)] :
    Flat ((J * I).subschemeι ≫ f) := by
  have := h.2
  apply LocalEquationCartier.flat_subscheme_of_local
  intro x
  obtain ⟨U, hx, d, hd, -⟩ := hasLocalEquation_of_isEffectiveCartierIdeal h.1 x
  obtain ⟨V, W, hxW, e, i, hr⟩ := shrink f hx hd
  refine ⟨V, W, hxW, e, ?_⟩
  rw [ideal_mul, Pi.mul_apply, hr]
  let := (f.appLE V.1 W.1 e).hom.toAlgebra
  have hI : Module.Flat Γ(S, V.1) (Γ(X, W.1) ⧸ I.ideal W) := flat_quotient I V W e
  have hJ := flat_quotient J V W e
  rw [hr] at hJ
  have : Module.Flat Γ(S, V.1) (Γ(X, W.1) ⧸ Ideal.span {(X.presheaf.map (homOfLE i).op).hom d}) := hJ
  exact flat_quotient_mul Γ(S, V.1) (regular_of_le_span h.1 W hr.le) (I.ideal W)

namespace IsBoundedMap

lemma chart_over (h : IsBoundedMap ξ J I) (f : X ⟶ S) (x : X) :
    ∃ (V : S.affineOpens) (W : X.affineOpens) (_ : x ∈ W.1) (_ : W.1 ≤ f ⁻¹ᵁ V.1)
      (r : Γ(X, W.1)), J.ideal W = Ideal.span {r} ∧ IsBounded (ξ.app W.1).hom r (I.ideal W) := by
  have := h.affine
  obtain ⟨U, hx, d, hd, hb⟩ := h.chart x
  obtain ⟨V, W, hxW, e, i, hr⟩ := shrink f hx hd
  obtain ⟨_, hs⟩ := isPushout_app (IsPullback.id_horiz ξ) U.2 W.2 i
  refine ⟨V, W, hxW, e, _, hr, ?_⟩
  rw [← I.map_ideal' (V := U) (homOfLE i).op]
  refine (hb.pushout hs (regular_of_le_span h.cartier W hr.le)).2.2 ?_
  apply regular_of_le_span h.cartier_comap ⟨_, W.2.preimage ξ⟩
  rw [ideal_comap_app, hr, Ideal.map_span, Set.image_singleton]
  exact le_rfl

theorem flat (h : IsBoundedMap ξ J I) [Flat f] [Flat (I.subschemeι ≫ f)] : Flat (ξ ≫ f) := by
  have := h.affine
  have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Flat := by
    intro R S T _ _ _ _ r _ g hg
    exact RingHom.Flat.comp (RingHom.Flat.holdsForLocalizationAway S r) hg
  rw [HasRingHomProperty.iff_exists_appLE (P := @Flat) hQ]
  intro z
  obtain ⟨V, W, hz, e, d, hd, hb⟩ := h.chart_over f (ξ z)
  refine ⟨V, ⟨_, W.2.preimage ξ⟩, hz, fun _ hy => e hy, ?_⟩
  have he : (ξ ≫ f).appLE V.1 (ξ ⁻¹ᵁ W.1) (fun _ hy => e hy) =
      f.appLE V.1 W.1 e ≫ ξ.app W.1 := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rw [he, CommRingCat.hom_comp]
  let := (f.appLE V.1 W.1 e).hom.toAlgebra
  let := (ξ.app W.1).hom.toAlgebra
  let := ((ξ.app W.1).hom.comp (f.appLE V.1 W.1 e).hom).toAlgebra
  have : IsScalarTower Γ(S, V.1) Γ(X, W.1) Γ(Z, ξ ⁻¹ᵁ W.1) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat Γ(S, V.1) Γ(X, W.1) := HasRingHomProperty.appLE @Flat f inferInstance V W e
  have : Module.Flat Γ(S, V.1) (Γ(X, W.1) ⧸ I.ideal W) := flat_quotient I V W e
  exact IsBounded.flat Γ(S, V.1) (C := Γ(Z, ξ ⁻¹ᵁ W.1)) hb

/-- The denominator remains a relative Cartier divisor on the bounded source. -/
theorem relative (h : IsBoundedMap ξ J I) [Flat (I.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)] :
    IsRelativeEffectiveCartierIdeal (ξ ≫ f) (J.comap ξ) := by
  have := h.affine
  refine ⟨h.cartier_comap, LocalEquationCartier.flat_subscheme_of_local _ _ fun z => ?_⟩
  obtain ⟨V, W, hz, e, d, hd, hb⟩ := h.chart_over f (ξ z)
  refine ⟨V, ⟨_, W.2.preimage ξ⟩, hz, fun _ hy => e hy, ?_⟩
  have he : (ξ ≫ f).appLE V.1 (ξ ⁻¹ᵁ W.1) (fun _ hy => e hy) =
      f.appLE V.1 W.1 e ≫ ξ.app W.1 := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rw [ideal_comap_app, hd, Ideal.map_span, Set.image_singleton, he, CommRingCat.hom_comp]
  let := (f.appLE V.1 W.1 e).hom.toAlgebra
  let := (ξ.app W.1).hom.toAlgebra
  let := ((ξ.app W.1).hom.comp (f.appLE V.1 W.1 e).hom).toAlgebra
  have : IsScalarTower Γ(S, V.1) Γ(X, W.1) Γ(Z, ξ ⁻¹ᵁ W.1) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat Γ(S, V.1) (Γ(X, W.1) ⧸ I.ideal W) := flat_quotient I V W e
  have hJ := flat_quotient J V W e
  rw [hd] at hJ
  have : Module.Flat Γ(S, V.1) (Γ(X, W.1) ⧸ Ideal.span {d}) := hJ
  exact IsBounded.flat_quotient Γ(S, V.1) (C := Γ(Z, ξ ⁻¹ᵁ W.1)) hb

/-- Arbitrary changes of the parameter preserve a bounded map with flat
numerator and denominator subschemes. -/
theorem baseChange (h : IsBoundedMap ξ J I) [Flat (I.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)]
    (sq : IsPullback a p f g) (sq' : IsPullback b ξ' ξ a) :
    IsBoundedMap ξ' (J.comap a) (I.comap a) := by
  have ht := (bc_comap RelativeEffectiveDivisorBaseChangeProof.relativeEffectiveDivisorBaseChange
    sq J ⟨h.cartier, inferInstance⟩).choose
  apply (h.pullback sq' ht.1).2
  have hs := (bc_comap RelativeEffectiveDivisorBaseChangeProof.relativeEffectiveDivisorBaseChange
    (sq'.paste_vert sq) (J.comap ξ) h.relative).choose
  rw [← comap_comp, sq'.w, comap_comp] at hs
  exact hs.1

/-- For two bounded families the unique cartesian comparison exists exactly
when the numerator pulls back to the prescribed numerator. -/
theorem existsUnique_pullback_iff (h : IsBoundedMap ξ J I)
    [Flat (I.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)] (sq : IsPullback a p f g)
    {K : X'.IdealSheafData} (h' : IsBoundedMap ξ' (J.comap a) K) :
    (∃! v : Z' ⟶ Z, IsPullback v ξ' ξ a) ↔ K = I.comap a := by
  constructor
  · rintro ⟨v, hv, -⟩
    exact h'.numerator.symm.trans (h.baseChange sq hv).numerator
  · rintro rfl
    exact h.existsUnique_pullback h'
      (h.baseChange sq (IsPullback.of_hasPullback ξ a)).cartier_comap

end IsBoundedMap

theorem IsFlatNumeratorIdeal.baseChange (h : IsFlatNumeratorIdeal f J I)
    (sq : IsPullback a p f g) : IsFlatNumeratorIdeal p (J.comap a) (I.comap a) := by
  have := h.2.1
  have := h.2.2
  exact ⟨(h.1.blowup.baseChange sq (IsPullback.of_hasPullback _ _)).isNumeratorIdeal,
    MorphismProperty.of_isPullback (P := @Flat) ((isPullback_comap a J).paste_vert sq) h.2.1,
    MorphismProperty.of_isPullback (P := @Flat) ((isPullback_comap a I).paste_vert sq) h.2.2⟩

end Langlands.AlgebraicGeometry.NormalizationModuli
