import Langlands.AlgebraicGeometry.NormalizationModuli.BoundedAlgebra
import Langlands.AlgebraicGeometry.NormalizationModuli.FiniteDivisor

/-! # Affine morphisms bounded by a divisor -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Picard Scheme.IdealSheafData

variable {X Z X' Z' : Scheme.{u}} {ξ : Z ⟶ X} {I J : X.IdealSheafData}
  {a : X' ⟶ X} {b : Z' ⟶ Z} {ξ' : Z' ⟶ X'}

/-- One denominator bounds the algebra on each member of an affine open cover.
The denominators generate `J` and the numerators generate `I`. -/
structure IsBoundedMap (ξ : Z ⟶ X) (J I : X.IdealSheafData) : Prop where
  affine : IsAffineHom ξ
  chart : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ d : Γ(X, U.1),
    J.ideal U = Ideal.span {d} ∧ IsBounded (ξ.app U.1).hom d (I.ideal U)

lemma ideal_comap_app [IsAffineHom ξ] (U : X.affineOpens) :
    (J.comap ξ).ideal ⟨_, U.2.preimage ξ⟩ = (J.ideal U).map (ξ.app U.1).hom := by
  rw [J.ideal_comap_of_le ξ U _ le_rfl, Scheme.Hom.appLE_eq_app]

lemma numerator_app [IsAffineHom ξ] (U : X.affineOpens) {d : Γ(X, U.1)}
    (hd : J.ideal U = Ideal.span {d}) :
    ((J.comap ξ).map ξ).ideal U = numeratorIdeal (ξ.app U.1).hom d := by
  rw [ideal_map_of_isAffineHom, ideal_comap_app, hd, Ideal.map_span, Set.image_singleton]
  rfl

namespace IsBoundedMap

lemma numerator (h : IsBoundedMap ξ J I) : (J.comap ξ).map ξ = I := by
  have := h.affine
  choose U hx d hd hb using h.chart
  refine ext_of_iSup_eq_top U (eq_top_iff.mpr fun x _ => ?_) ?_
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  · exact fun x => (numerator_app (U x) (hd x)).trans (hb x).numerators

lemma le (h : IsBoundedMap ξ J I) : J ≤ I := by
  rw [← h.numerator]
  exact le_map_comap _ _

lemma comap_eq (h : IsBoundedMap ξ J I) : I.comap ξ = J.comap ξ := by
  refine le_antisymm (le_map_iff_comap_le.mp h.numerator.ge) ?_
  exact comap_mono ξ h.le

lemma sq (h : IsBoundedMap ξ J I) : I ^ 2 = J * I := by
  choose U hx d hd hb using h.chart
  refine ext_of_iSup_eq_top U (eq_top_iff.mpr fun x _ => ?_) ?_
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  · intro x
    rw [ideal_pow, Pi.pow_apply, ideal_mul, Pi.mul_apply, hd, (hb x).sq]

lemma cartier (h : IsBoundedMap ξ J I) : IsEffectiveCartierIdeal J := by
  apply LocalEquationCartier.isEffectiveCartierIdeal_of_local
  intro x
  obtain ⟨U, hx, d, hd, hb⟩ := h.chart x
  refine ⟨U, hx, d, hd, ?_⟩
  intro s t he
  change d * s = d * t at he
  have H := congrArg (ξ.app U.1).hom he
  rw [map_mul, map_mul] at H
  exact hb.injective (hb.regular H)

lemma cartier_comap (h : IsBoundedMap ξ J I) : IsEffectiveCartierIdeal (J.comap ξ) := by
  have := h.affine
  apply LocalEquationCartier.isEffectiveCartierIdeal_of_local
  intro z
  obtain ⟨U, hx, d, hd, hb⟩ := h.chart (ξ z)
  refine ⟨⟨_, U.2.preimage ξ⟩, hx, (ξ.app U.1).hom d, ?_, hb.regular⟩
  rw [ideal_comap_app, hd, Ideal.map_span, Set.image_singleton]

/-- Base change of numerators needs regularity of the new denominator on the
new target only. If regularity also holds on the new source, the map is bounded. -/
theorem pullback (h : IsBoundedMap ξ J I) (sq : IsPullback b ξ' ξ a)
    (hc : IsEffectiveCartierIdeal (J.comap a)) :
    ((J.comap a).comap ξ').map ξ' = I.comap a ∧
      (IsEffectiveCartierIdeal ((J.comap a).comap ξ') →
        IsBoundedMap ξ' (J.comap a) (I.comap a)) := by
  have := h.affine
  have ha : IsAffineHom ξ' := MorphismProperty.of_isPullback (P := @IsAffineHom) sq h.affine
  have H : ∀ x : X', ∃ V : X'.affineOpens, x ∈ V.1 ∧ ∃ e : Γ(X', V.1),
      (J.comap a).ideal V = Ideal.span {e} ∧
      numeratorIdeal (ξ'.app V.1).hom e = (I.comap a).ideal V ∧
      (IsLeftRegular ((ξ'.app V.1).hom e) →
        IsBounded (ξ'.app V.1).hom e ((I.comap a).ideal V)) := by
    intro x
    obtain ⟨U, hx, d, hd, hb⟩ := h.chart (a x)
    obtain ⟨V, hV, hxV, i⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := a ⁻¹ᵁ U.1) hx
    obtain ⟨_, hs⟩ := isPushout_app sq U.2 hV i
    have he : (J.comap a).ideal ⟨V, hV⟩ = Ideal.span {(a.appLE U.1 V i).hom d} := by
      rw [J.ideal_comap_of_le a U _ i, hd, Ideal.map_span, Set.image_singleton]
    refine ⟨⟨V, hV⟩, hxV, _, he, ?_⟩
    rw [I.ideal_comap_of_le a U _ i]
    exact (hb.pushout hs (regular_of_le_span hc _ he.le)).2
  choose V hx e he hnum hb using H
  constructor
  · refine ext_of_iSup_eq_top V (eq_top_iff.mpr fun x _ => ?_) ?_
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
    · exact fun x => (numerator_app (V x) (he x)).trans (hnum x)
  · intro hr
    refine ⟨ha, fun x => ⟨V x, hx x, e x, he x, hb x ?_⟩⟩
    apply regular_of_le_span hr ⟨_, (V x).2.preimage ξ'⟩
    rw [ideal_comap_app, he, Ideal.map_span, Set.image_singleton]

section Lifting

variable {W : Scheme.{u}} {g : W ⟶ X}

private lemma local_lift (h : IsBoundedMap ξ J I) (hc : IsEffectiveCartierIdeal (J.comap g))
    (hle : I.comap g ≤ J.comap g) (w : W) :
    ∃ V : W.affineOpens, w ∈ V.1 ∧ ∃ v : V.1.toScheme ⟶ Z, v ≫ ξ = V.1.ι ≫ g ∧
      ∀ k : W ⟶ Z, k ≫ ξ = g → V.1.ι ≫ k = v := by
  have := h.affine
  obtain ⟨U, hw, d, hd, hb⟩ := h.chart (g w)
  obtain ⟨V, hV, hwV, i⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := g ⁻¹ᵁ U.1) hw
  let r := g.appLE U.1 V i
  have hd' : (J.comap g).ideal ⟨V, hV⟩ = Ideal.span {r.hom d} := by
    rw [J.ideal_comap_of_le g U _ i, hd, Ideal.map_span, Set.image_singleton]
  have hle' : I.ideal U ≤ numeratorIdeal r.hom d := by
    rw [numeratorIdeal, ← Ideal.map_le_iff_le_comap, ← hd']
    have H := hle ⟨V, hV⟩
    rw [I.ideal_comap_of_le g U _ i] at H
    exact H
  obtain ⟨φ, hφ, hu⟩ := (hb.existsUnique_lift r.hom (regular_of_le_span hc _ hd'.le)).mpr hle'
  let ψ := CommRingCat.ofHom φ
  have hψ : ξ.app U.1 ≫ ψ = r := CommRingCat.hom_ext hφ
  refine ⟨⟨V, hV⟩, hwV, hV.isoSpec.hom ≫ Spec.map ψ ≫ (U.2.preimage ξ).fromSpec, ?_, ?_⟩
  · have H := IsAffineOpen.SpecMap_appLE_fromSpec ξ U.2 (U.2.preimage ξ) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at H
    rw [Category.assoc, Category.assoc, ← H, ← Spec.map_comp_assoc, hψ,
      IsAffineOpen.SpecMap_appLE_fromSpec g U.2 hV i, hV.isoSpec_hom_fromSpec_assoc]
  · intro k hk
    have j : V ≤ k ⁻¹ᵁ ξ ⁻¹ᵁ U.1 := by rw [← Scheme.Hom.comp_preimage, hk]; exact i
    have he : ξ.app U.1 ≫ k.appLE _ V j = r := by
      dsimp [r]
      subst g
      exact (Scheme.Hom.comp_appLE k ξ U.1 V i).symm
    have he' : k.appLE _ V j = ψ := CommRingCat.hom_ext
      (hu _ (congrArg CommRingCat.Hom.hom he))
    rw [← he', IsAffineOpen.SpecMap_appLE_fromSpec k (U.2.preimage ξ) hV j,
      hV.isoSpec_hom_fromSpec_assoc]

lemma lift_unique (h : IsBoundedMap ξ J I) (hc : IsEffectiveCartierIdeal (J.comap g))
    {k l : W ⟶ Z} (hk : k ≫ ξ = g) (hl : l ≫ ξ = g) : k = l := by
  have hle : I.comap g ≤ J.comap g := by
    rw [← hk, comap_comp, comap_comp, h.comap_eq]
  choose V hv v _ hu using h.local_lift hc hle
  have hV : ⨆ w, (V w).1 = ⊤ := eq_top_iff.mpr fun w _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨w, hv w⟩
  apply Scheme.Cover.hom_ext (W.openCoverOfIsOpenCover _ hV)
  exact fun w => (hu w k hk).trans (hu w l hl).symm

open RelativeEffectiveCartierLocus

/-- A map along which the denominator stays Cartier has a unique lift exactly
when the numerators become divisible by the denominator. -/
theorem existsUnique_lift (h : IsBoundedMap ξ J I) (hc : IsEffectiveCartierIdeal (J.comap g)) :
    (∃! v : W ⟶ Z, v ≫ ξ = g) ↔ I.comap g ≤ J.comap g := by
  constructor
  · rintro ⟨v, rfl, -⟩
    rw [comap_comp, comap_comp, h.comap_eq]
  intro hle
  choose V hv v he _ using h.local_lift hc hle
  have hV : ⨆ w, (V w).1 = ⊤ := eq_top_iff.mpr fun w _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨w, hv w⟩
  let 𝒰 := W.openCoverOfIsOpenCover _ hV
  let k : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Z := v
  have hcomp : ∀ i, k i ≫ ξ = 𝒰.f i ≫ g := he
  suffices ∃ k : W ⟶ Z, k ≫ ξ = g by
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk, fun _ hl => h.lift_unique hc hl hk⟩
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 k fun i j => ?_, Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_⟩
  · let r := pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i
    have hc' : IsEffectiveCartierIdeal (J.comap (r ≫ g)) := by
      rw [comap_comp]
      apply LocalEquationCartier.isEffectiveCartierIdeal_of_local
      intro x
      exact hasLocalEquation_comap r (hasLocalEquation_of_isEffectiveCartierIdeal hc _)
    apply h.lift_unique hc'
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hcomp i)).trans
        (Category.assoc _ _ _).symm)
    · dsimp only [r]
      rw [Category.assoc, hcomp, Category.assoc, pullback.condition_assoc]
  · rw [Scheme.Cover.ι_glueMorphisms_assoc, hcomp]

end Lifting

/-- A bounded map is determined up to unique isomorphism over its target by
its numerator and denominator ideals. -/
theorem existsUnique_iso {Z₁ : Scheme.{u}} {η : Z₁ ⟶ X}
    (h : IsBoundedMap ξ J I) (h' : IsBoundedMap η J I) :
    ∃! e : Z ≅ Z₁, e.hom ≫ η = ξ := by
  obtain ⟨v, hv, hu⟩ := (h'.existsUnique_lift h.cartier_comap).mpr h.comap_eq.le
  obtain ⟨w, hw, -⟩ := (h.existsUnique_lift h'.cartier_comap).mpr h'.comap_eq.le
  have hvw : v ≫ w = 𝟙 _ := h.lift_unique h.cartier_comap (by rw [Category.assoc, hw, hv])
    (Category.id_comp _)
  have hwv : w ≫ v = 𝟙 _ := h'.lift_unique h'.cartier_comap (by rw [Category.assoc, hv, hw])
    (Category.id_comp _)
  exact ⟨⟨v, w, hvw, hwv⟩, hv, fun e he => Iso.ext (hu e.hom he)⟩

/-- If the denominator remains Cartier on the fibre product, equality of
numerator ideals after pullback gives the unique cartesian map. -/
theorem existsUnique_pullback (h : IsBoundedMap ξ J I)
    (h' : IsBoundedMap ξ' (J.comap a) (I.comap a))
    (hc : IsEffectiveCartierIdeal ((J.comap a).comap (pullback.snd ξ a))) :
    ∃! v : Z' ⟶ Z, IsPullback v ξ' ξ a := by
  have hpb := (h.pullback (IsPullback.of_hasPullback ξ a) h'.cartier).2 hc
  obtain ⟨e, he, -⟩ := h'.existsUnique_iso hpb
  have H : IsPullback (e.hom ≫ pullback.fst ξ a) ξ' ξ a :=
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he]⟩
      e rfl he
  refine ⟨_, H, fun v hv => ?_⟩
  have hr : IsEffectiveCartierIdeal (J.comap (ξ' ≫ a)) := by
    rw [comap_comp]
    exact h'.cartier_comap
  exact h.lift_unique hr hv.w H.w

end IsBoundedMap

end Langlands.AlgebraicGeometry.NormalizationModuli
