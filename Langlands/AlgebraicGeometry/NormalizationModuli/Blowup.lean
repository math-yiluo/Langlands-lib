import Langlands.AlgebraicGeometry.NormalizationModuli.BoundedMap
import Langlands.AlgebraicGeometry.BlowupChartProof

/-! # Realizing numerator ideals by a single chart on each affine open -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped nonZeroDivisors

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Picard Langlands.GroupScheme.Dilatation

/-- The quadratic condition puts the entire affine blowup in the chart at `d`. -/
theorem basicOpen_reesX_eq_top_of_sq {A : Type u} [CommRing A] {I : Ideal A} {d : A}
    (hd : d ∈ I) (hsq : I ^ 2 ≤ Ideal.span {d} * I) :
    Proj.basicOpen (reesGrading I) (reesX I d hd) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← AffineBlowup.iSup_basicOpen_reesX_eq_top I]
  refine iSup_le fun a => ?_
  have ha : a.val * a.val ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul a.2 a.2
  obtain ⟨c, hc, he⟩ := Ideal.mem_span_singleton_mul.mp (hsq ha)
  have hmul : reesX I a.val a.2 ^ 2 = reesX I d hd * reesX I c hc := by
    apply Subtype.ext
    simp [pow_two, Polynomial.monomial_mul_monomial, he]
  rw [← Proj.basicOpen_pow _ _ 2 (by decide), hmul, Proj.basicOpen_mul]
  exact inf_le_left

variable {X Z : Scheme.{u}} {J I : X.IdealSheafData}

lemma blowupChart_opensRange (U : X.affineOpens) {d : Γ(X, U.1)}
    (hd : d ∈ I.ideal U) (hsq : I.ideal U ^ 2 ≤ Ideal.span {d} * I.ideal U) :
    (I.blowupChart U hd).opensRange = I.blowupMap ⁻¹ᵁ U.1 := by
  have H := AffineBlowup.opensRange_chart (I.ideal U) (reesX (I.ideal U) d hd)
    (reesX_mem (I.ideal U) d hd)
  rw [basicOpen_reesX_eq_top_of_sq hd hsq] at H
  rw [I.blowupMap_preimage U]
  apply TopologicalSpace.Opens.ext
  change Set.range (I.blowupChart U hd) = Set.range (I.blowupι U)
  rw [Scheme.IdealSheafData.blowupChart, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, show Set.range _ = Set.univ from congrArg SetLike.coe H, Set.image_univ]

private lemma bounded_of_bijective_comp {A C D : Type u} [CommRing A] [CommRing C] [CommRing D]
    {f : A →+* C} {e : C →+* D} {d : A} {I : Ideal A}
    (he : Function.Bijective e) (h : IsBounded (e.comp f) d I) : IsBounded f d I := by
  refine ⟨fun _ _ ha => h.injective (congrArg e ha), ?_, ?_, ?_⟩
  · intro a b hab
    change f d * a = f d * b at hab
    have H := congrArg e hab
    rw [map_mul, map_mul] at H
    exact he.1 (h.regular H)
  · intro c
    obtain ⟨a, ha⟩ := h.bound (e c)
    refine ⟨a, he.1 ?_⟩
    rw [map_mul]
    exact ha
  · rw [← h.numerators]
    ext a
    rw [mem_numeratorIdeal, mem_numeratorIdeal]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨e c, by rw [RingHom.comp_apply, hc, map_mul]; rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := he.2 z
      exact ⟨c, he.1 (by rw [map_mul]; exact hz)⟩

private lemma bounded_of_chart {ξ : Z ⟶ X} (U : X.affineOpens) {d : Γ(X, U.1)}
    {C : CommRingCat.{u}} (φ : Γ(X, U.1) ⟶ C) (j : Spec C ⟶ Z) [IsOpenImmersion j]
    (hr : j.opensRange = ξ ⁻¹ᵁ U.1) (he : j ≫ ξ = Spec.map φ ≫ U.2.fromSpec)
    (hb : IsBounded φ.hom d (I.ideal U)) :
    IsAffineOpen (ξ ⁻¹ᵁ U.1) ∧ IsBounded (ξ.app U.1).hom d (I.ideal U) := by
  refine ⟨hr ▸ isAffineOpen_opensRange j, ?_⟩
  have i : ⊤ ≤ j ⁻¹ᵁ ξ ⁻¹ᵁ U.1 := by rw [← hr]; exact fun x _ => ⟨x, rfl⟩
  have : IsIso (j.appLE (ξ ⁻¹ᵁ U.1) ⊤ i) := by
    have := j.isIso_app _ hr.ge
    have : IsIso (homOfLE i) := by
      rw [show homOfLE i = eqToHom (le_antisymm i le_top) from Subsingleton.elim _ _]
      infer_instance
    unfold Scheme.Hom.appLE
    infer_instance
  let e := j.appLE (ξ ⁻¹ᵁ U.1) ⊤ i ≫ (Scheme.ΓSpecIso C).hom
  have eq : ξ.app U.1 ≫ e = φ := by
    dsimp [e]
    erw [← Category.assoc, ← Scheme.Hom.comp_appLE j ξ U.1 ⊤ i, Scheme.Hom.appLE_eq_of_eq he,
      appLE_top_specMap_fromSpec, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hbij : Function.Bijective e.hom := (asIso e).commRingCatIsoToRingEquiv.bijective
  apply bounded_of_bijective_comp hbij
  rw [← CommRingCat.hom_comp, eq]
  exact hb

set_option backward.isDefEq.respectTransparency false in
private lemma bounded_blowup_chart (U : X.affineOpens) {d : Γ(X, U.1)}
    (hr : d ∈ (Γ(X, U.1))⁰) (hd : d ∈ I.ideal U)
    (hsq : I.ideal U ^ 2 ≤ Ideal.span {d} * I.ideal U) :
    IsAffineOpen (I.blowupMap ⁻¹ᵁ U.1) ∧ IsBounded (I.blowupMap.app U.1).hom d (I.ideal U) := by
  let e := (AffineBlowup.homogeneousAwayEquivChart (I.ideal U) hd).trans
    (Subalgebra.equivOfEq _ _ (coordinateAlgebra_eq_chartRing d (I.ideal U)).symm).toRingEquiv
  let φ := CommRingCat.ofHom (algebraMap Γ(X, U.1) (coordinateAlgebra d (I.ideal U)))
  refine bounded_of_chart U φ (Spec.map e.toCommRingCatIso.hom ≫ I.blowupChart U hd)
    ?_ ?_ (isBounded_coordinateAlgebra hr hd hsq)
  · rw [Scheme.Hom.opensRange_comp_of_isIso, blowupChart_opensRange U hd hsq]
  · rw [Category.assoc, I.blowupChart_comp_blowupMap, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext r
    have H := congrArg Subtype.val (AffineBlowup.homogeneousAwayToChart_awayAlgebraMap (I.ideal U) hd r)
    exact H

/-- The conditions on the numerator ideal for a single division by a Cartier ideal. -/
def IsNumeratorIdeal (J I : X.IdealSheafData) : Prop :=
  IsEffectiveCartierIdeal J ∧ J ≤ I ∧ I ^ 2 ≤ J * I

theorem IsBoundedMap.isNumeratorIdeal {ξ : Z ⟶ X} (h : IsBoundedMap ξ J I) :
    IsNumeratorIdeal J I := ⟨h.cartier, h.le, h.sq.le⟩

/-- The blowup realizes the prescribed numerator ideal for any Cartier denominator. -/
theorem IsNumeratorIdeal.blowup (h : IsNumeratorIdeal J I) :
    IsBoundedMap I.blowupMap J I := by
  have H : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ d : Γ(X, U.1),
      J.ideal U = Ideal.span {d} ∧ IsAffineOpen (I.blowupMap ⁻¹ᵁ U.1) ∧
      IsBounded (I.blowupMap.app U.1).hom d (I.ideal U) := by
    intro x
    obtain ⟨U, hx, d, hd, hr⟩ := RelativeEffectiveCartierLocus.hasLocalEquation_of_isEffectiveCartierIdeal
      h.1 x
    have hm : d ∈ I.ideal U := h.2.1 U (by rw [hd]; exact Ideal.mem_span_singleton_self d)
    have hs : I.ideal U ^ 2 ≤ Ideal.span {d} * I.ideal U := by rw [← hd]; exact h.2.2 U
    refine ⟨U, hx, d, hd, bounded_blowup_chart U ?_ hm hs⟩
    rw [← isRegular_iff_mem_nonZeroDivisors]
    refine ⟨hr, fun a b hab => hr ?_⟩
    change a * d = b * d at hab
    change d * a = d * b
    rwa [mul_comm d, mul_comm d]
  choose U hx d hd ha hb using H
  refine ⟨?_, fun x => ⟨U x, hx x, d x, hd x, hb x⟩⟩
  exact isAffineHom_of_forall_exists_isAffineOpen _ fun x => ⟨_, hx x, (U x).2, ha x⟩

/-- Under finite generation the blowup is finite, being proper and affine. -/
theorem IsNumeratorIdeal.finite_blowup (h : IsNumeratorIdeal J I)
    (hfg : ∀ U : X.affineOpens, (I.ideal U).FG) : IsFinite I.blowupMap := by
  have := I.isProper_blowupMap hfg
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, h.blowup.affine⟩,
      inferInstance⟩

theorem isNumeratorIdeal_iff : IsNumeratorIdeal J I ↔
    ∃ (Z : Scheme.{u}) (ξ : Z ⟶ X), IsBoundedMap ξ J I :=
  ⟨fun h => ⟨_, _, h.blowup⟩, fun ⟨_, _, h⟩ => h.isNumeratorIdeal⟩

end Langlands.AlgebraicGeometry.NormalizationModuli
