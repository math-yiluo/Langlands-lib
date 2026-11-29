import Langlands.AlgebraicGeometry.Picard.CartierIdealStalks
import Langlands.AlgebraicGeometry.Picard.PrimeDivisorPullback

/-! # Vertical Cartier ideals for morphisms with geometrically integral fibres -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.VerticalCartierIdeal

open CartierIdealStalks PrimeDivisor RelativeEffectiveCartierLocus
open Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- Pulling back a Cartier ideal to an integral scheme preserves the Cartier property
when the image of the generic point lies off the support. -/
theorem isEffectiveCartierIdeal_comap_of_genericPoint
    [IsIntegral Y] (f : Y ⟶ X) {I : X.IdealSheafData}
    (hI : IsEffectiveCartierIdeal I) (hgen : f (genericPoint Y) ∉ I.support) :
    IsEffectiveCartierIdeal (I.comap f) := by
  apply LocalEquationCartier.isEffectiveCartierIdeal_of_local
  intro y
  obtain ⟨U, hU, a, ha, _⟩ := hasLocalEquation_of_isEffectiveCartierIdeal hI (f y)
  obtain ⟨V, hV, hyV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ f ⁻¹ᵁ U.1 from hU)
  let b := f.appLE U.1 V hVU a
  have hVb : (I.comap f).ideal ⟨V, hV⟩ = Ideal.span {b} := by
    rw [I.ideal_comap_of_le f U ⟨V, hV⟩ hVU, ha, Ideal.map_span, Set.image_singleton]
  have hb : b ≠ 0 := by
    intro h
    have hηV := (genericPoint_specializes y).mem_open V.isOpen hyV
    have hη : genericPoint Y ∉ (I.comap f).support := by
      rw [support_comap]
      exact hgen
    have ht := stalkIdeal_eq_top_of_not_mem (I.comap f) hη
    rw [stalkIdeal_eq (I.comap f) (genericPoint Y) ⟨V, hV⟩ hηV, hVb,
      h, Ideal.span_singleton_zero, Ideal.map_bot] at ht
    exact bot_ne_top ht
  let : Nonempty V := ⟨⟨y, hyV⟩⟩
  refine ⟨⟨V, hV⟩, hyV, b, hVb, ?_⟩
  exact (isSMulRegular_iff_right_eq_zero_of_smul).mpr fun _ e ↦
    (mul_eq_zero.mp e).resolve_left hb

private theorem section_apply (q : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ q = 𝟙 X)
    (x : X) : q (s x) = x := by
  change (s ≫ q) x = (𝟙 X) x
  rw [hs]

private theorem mem_support_closureIdeal (x z : X) :
    z ∈ (closureIdeal x).support ↔ x ⤳ z := by
  rw [specializes_iff_mem_closure]
  change z ∈ ((closureIdeal x).support : Set X) ↔ _
  rw [← range_subschemeι]
  change z ∈ Set.range (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι ↔ _
  rw [ReducedSubscheme.range_subschemeι_vanishingIdeal]
  rfl

variable [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (q : Y ⟶ X) [Flat q] [GeometricallyIntegral q] [UniversallyOpen q]
  (s : X ⟶ Y) (hs : s ≫ q = 𝟙 X)

include hs in
/-- A Cartier ideal supported over the complement of a dense open descends to the base.
Its descent is its restriction along any section of the morphism. -/
theorem eq_comap_section_of_vertical
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    {I : Y.IdealSheafData} (hI : IsEffectiveCartierIdeal I)
    (hgen : ∀ y : Y, q y = genericPoint X → y ∉ I.support) :
    (I.comap s).comap q = I := by
  have hI₀ : IsEffectiveCartierIdeal (I.comap s) :=
    isEffectiveCartierIdeal_comap_of_genericPoint s hI
      (hgen (s (genericPoint X)) (section_apply q s hs _))
  have hI₁ : IsEffectiveCartierIdeal ((I.comap s).comap q) := by
    apply LocalEquationCartier.isEffectiveCartierIdeal_of_local
    intro y
    exact hasLocalEquation_comap q (hasLocalEquation_of_isEffectiveCartierIdeal hI₀ (q y))
  apply eq_of_stalkIdeal_eq_coheight_one hY hI₁ hI
  intro y hy
  let x := q y
  by_cases hx : x = genericPoint X
  · rw [stalkIdeal_eq_top_of_not_mem I (hgen y hx), stalkIdeal_comap, stalkIdeal_comap,
      stalkIdeal_eq_top_of_not_mem I (hgen (s x) ((section_apply q s hs x).trans hx)),
      Ideal.map_top, Ideal.map_top]
  let w := s x
  let J := closureIdeal x
  let P := J.comap q
  have hwx : q w = x := section_apply q s hs x
  have hx₁ := coheight_one_of_map_ne_genericPoint q hy hx
  have hP : P = closureIdeal y := closureIdeal_comap_of_coheight_one q hy hx
  have hws : w ∈ P.support := by
    rw [show P.support = J.support.preimage q.continuous from support_comap J q]
    change q w ∈ J.support
    rw [hwx]
    exact (mem_support_closureIdeal x x).2 specializes_rfl
  have hwy : y ⤳ w := by
    rw [hP] at hws
    exact (mem_support_closureIdeal y w).1 hws
  obtain ⟨U, hxU, a, ha0, ha⟩ := exists_affine_equation x hx₁ hX x
  have hqwU : q w ∈ U.1 := hwx ▸ hxU
  let r := q.stalkMap w (X.presheaf.germ U.1 (q w) hqwU a)
  have hPw : stalkIdeal P w = Ideal.span {r} := by
    rw [stalkIdeal_comap, stalkIdeal_eq J (q w) U hqwU, ha,
      Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have hr : Prime r := by
    have hprime : (stalkIdeal P w).IsPrime := by
      rw [hP]
      obtain ⟨V, hV, hwV, _⟩ :=
        exists_isAffineOpen_mem_and_subset (show w ∈ (⊤ : Y.Opens) from trivial)
      rw [stalkIdeal_eq (closureIdeal y) w ⟨V, hV⟩ hwV]
      exact closureIdeal_stalk_isPrime y w hwy ⟨V, hV⟩ hwV
    have hinj : Function.Injective (q.stalkMap w).hom := by
      let := (q.stalkMap w).hom.toAlgebra
      have : Module.FaithfullyFlat (X.presheaf.stalk (q w)) (Y.presheaf.stalk w) :=
        @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap q w)
          (q.toLRSHom.prop w)
      exact (show (q.stalkMap w).hom.FaithfullyFlat from this).injective
    have hr0 : r ≠ 0 := by
      intro e
      apply ha0
      apply germ_injective_of_isIntegral X (q w) hqwU
      have hg := hinj (e.trans (map_zero (q.stalkMap w).hom).symm)
      exact hg.trans (map_zero (X.presheaf.germ U.1 (q w) hqwU).hom).symm
    exact (Ideal.span_singleton_prime hr0).mp (hPw ▸ hprime)
  have hrad : r ∈ (stalkIdeal I w).radical := by
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.mem_vanishingIdeal]
    intro p hp
    change stalkIdeal I w ≤ p.asIdeal at hp
    let z := Y.fromSpecStalk w p
    have hzI : z ∈ I.support := (stalkIdeal_le_iff I w p).mp hp
    have hzx : q z ⤳ x := by
      have hzw : z ⤳ w := by
        simpa only [z, Scheme.fromSpecStalk_closedPoint] using
          (IsLocalRing.specializes_closedPoint p).map (Y.fromSpecStalk w).continuous
      simpa only [hwx] using hzw.map q.continuous
    have hzq : q z = x := by
      by_contra hne
      exact hgen z (eq_genericPoint_of_proper_generization hx₁ hzx hne) hzI
    have hzP : z ∈ P.support := by
      rw [show P.support = J.support.preimage q.continuous from support_comap J q]
      change q z ∈ J.support
      rw [hzq]
      exact (mem_support_closureIdeal x x).2 specializes_rfl
    exact ((stalkIdeal_le_iff P w p).mpr hzP)
      (hPw.symm ▸ Ideal.mem_span_singleton_self r)
  obtain ⟨b, _, hb⟩ := stalkIdeal_eq_span hI w
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hrad
  have hdiv : b ∣ r ^ k := Ideal.mem_span_singleton.mp (hb ▸ hk)
  obtain ⟨n, _, hn⟩ := (dvd_prime_pow hr k).mp hdiv
  have hIw : stalkIdeal I w = stalkIdeal P w ^ n := by
    rw [hb, hPw, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr hn
  have hIy : stalkIdeal I y = stalkIdeal P y ^ n := by
    rw [← stalkIdeal_specializes I hwy, hIw, Ideal.map_pow, stalkIdeal_specializes P hwy]
  have hIs : stalkIdeal (I.comap s) x = stalkIdeal J x ^ n := by
    rw [stalkIdeal_comap]
    change (stalkIdeal I w).map (s.stalkMap x).hom = _
    rw [hIw, Ideal.map_pow, ← stalkIdeal_comap]
    change stalkIdeal ((J.comap q).comap s) x ^ n = _
    rw [← comap_comp, hs, comap_id]
  rw [stalkIdeal_comap]
  change (stalkIdeal (I.comap s) x).map (q.stalkMap y).hom = _
  rw [hIs, Ideal.map_pow, ← stalkIdeal_comap, hIy]

end Langlands.AlgebraicGeometry.Picard.VerticalCartierIdeal
