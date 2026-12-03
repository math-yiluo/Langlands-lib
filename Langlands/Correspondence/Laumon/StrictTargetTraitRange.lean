import Langlands.Correspondence.Laumon.StrictTargetTraitStructure
import Langlands.Correspondence.Laumon.EndTraitHenselizationProof
import Langlands.CommutativeAlgebra.StrictlyHenselianSplitting

/-!
# Subrings of the strict end ring containing the branch of a henselian trait

Let `κ` be a finite field, `R = endRing κ` the end ring and `R^nr = endStrictRing κ` the strict
end ring. A local injection `φ : A → R^nr` from a strictly henselian local ring is surjective as
soon as its composite with some ring map `k[x] → A` is the branch map `x ↦ a + t` of a subfield
`k ⊆ κ` and `a ∈ κ` (`surjective_of_comp_eq_branch`).
-/

noncomputable section

universe u

open Polynomial IsLocalRing

namespace Langlands.Henniart.Laumon

section Algebra

variable {κ : Type u} [Field κ]

/-- The inclusion of the end ring into the strict end ring is injective. -/
theorem endStrictRingHom_injective : Function.Injective (endStrictRingHom κ) := by
  intro x y h
  have h' : endUnramifiedInclusion κ (x : endField κ) = endUnramifiedInclusion κ (y : endField κ) :=
    congrArg Subtype.val h
  exact Subtype.ext ((endUnramifiedInclusion κ).injective h')

/-- The inclusion of the end ring into the strict end ring is a local homomorphism. -/
instance isLocalHom_endStrictRingHom : IsLocalHom (endStrictRingHom κ) := by
  refine ⟨fun r hr => ?_⟩
  by_contra hnu
  have hm : r ∈ maximalIdeal (endRing κ) := (mem_maximalIdeal r).2 hnu
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (endTraitHenselization κ).2.2.1,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, rfl⟩ := hm
  rw [map_mul] at hr
  exact (mem_maximalIdeal _).1 (Ideal.mul_mem_left _ _ (strictUniformizer_mem_maximalIdeal κ)) hr

/-- The chart coordinate `k[x] → R`, `x ↦ t`, is injective. -/
theorem endChartCoordinate_injective (e : FourierEnd) :
    Function.Injective (endChartCoordinate κ e) := by
  intro p q h
  have := congrArg (endPowerSeriesHom κ) h
  rw [endPowerSeriesHom_endChartCoordinate, endPowerSeriesHom_endChartCoordinate] at this
  exact Polynomial.coe_injective κ this

/-- The chart coordinate pulls the maximal ideal of the end ring back to `(x)`. -/
theorem comap_endChartCoordinate_maximalIdeal (e : FourierEnd) :
    Ideal.comap (endChartCoordinate κ e) (maximalIdeal (endRing κ)) = Ideal.span {X} := by
  ext p
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_endResidue_ne_zero,
    endResidue_endChartCoordinate, not_not, Ideal.mem_span_singleton, X_dvd_iff]

variable {k : Type u} [Field k] [Algebra k κ]

/-- The branch map `k[x] → R`, `x ↦ a + t`, is the chart coordinate after the substitution
`x ↦ x + a` over `κ`. -/
theorem eval₂RingHom_branch_eq (a : κ) (e : FourierEnd) :
    Polynomial.eval₂RingHom ((endConstantHom κ).comp (algebraMap k κ))
        (endConstantHom κ a + endUniformizer κ e) =
      (endChartCoordinate κ e).comp ((Polynomial.compRingHom (X + C a)).comp
        (Polynomial.mapRingHom (algebraMap k κ))) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp [endChartCoordinate]
  · simp [endChartCoordinate, add_comm]

/-- The branch map `k[x] → R`, `x ↦ a + t`, is injective. -/
theorem eval₂RingHom_branch_injective (a : κ) (e : FourierEnd) :
    Function.Injective (Polynomial.eval₂RingHom ((endConstantHom κ).comp (algebraMap k κ))
      (endConstantHom κ a + endUniformizer κ e)) := by
  rw [eval₂RingHom_branch_eq]
  intro p q h
  apply Polynomial.map_injective _ (algebraMap k κ).injective
  apply taylor_injective a
  rw [taylor_apply, taylor_apply]
  simpa using endChartCoordinate_injective e h

/-- The chart coordinate `κ[x] → R`, `x ↦ t`, followed by a ring map `ι : R → B`, takes values in
every subring of `B` containing the images of the constants and of the uniformizer. -/
theorem endChartCoordinate_mem_of_mem {B : Type*} [CommRing B] (ι : endRing κ →+* B)
    (S : Subring B) (hκ : ∀ c, ι (endConstantHom κ c) ∈ S)
    (ht : ι (endUniformizer κ .zero) ∈ S) (p : κ[X]) :
    ι (endChartCoordinate κ .zero p) ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [RingHom.map_add, RingHom.map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [endChartCoordinate, coe_eval₂RingHom, eval₂_monomial, RingHom.map_mul, RingHom.map_pow]
    exact mul_mem (hκ c) (pow_mem ht n)

/-- Let `ι : R → B` be a local map from the end ring to a henselian local ring and `φ : A → B` a
local injection from a henselian local ring whose image contains the image of `κ[t]`. Then the
image of `φ` contains the image of `ι`: the image of `φ` is a henselian local ring containing the
image of `κ[t]`, and the henselian property of `R` over `κ[t]` gives a local map from `R` to the
image of `φ`, which composed with the inclusion equals `ι` by uniqueness. -/
theorem mem_range_of_endChartCoordinate_mem_range {B : Type u} [CommRing B]
    [HenselianLocalRing B] (ι : endRing κ →+* B) [IsLocalHom ι] {A : Type u} [CommRing A]
    [HenselianLocalRing A] (φ : A →+* B) (hφ : Function.Injective φ) [IsLocalHom φ]
    (h : ∀ p, ι (endChartCoordinate κ .zero p) ∈ φ.range) (r : endRing κ) : ι r ∈ φ.range := by
  let φ₀ := ι.comp (endChartCoordinate κ .zero)
  let eH : A ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun x y h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have : HenselianLocalRing φ.range := .of_ringEquiv eH
  have : IsLocalHom φ.range.subtype := by
    refine ⟨fun y hu => ?_⟩
    obtain ⟨z, hz⟩ := y.2
    have hz' : eH z = y := Subtype.ext hz
    change IsUnit (y : B) at hu
    rw [← hz] at hu
    rw [← hz']
    exact (isUnit_of_map_unit φ z hu).map eH
  let φH : κ[X] →+* φ.range := φ₀.codRestrict φ.range h
  have hcomapB : Ideal.comap φ₀ (maximalIdeal B) = Ideal.span {X} := by
    change Ideal.comap (ι.comp (endChartCoordinate κ .zero)) _ = _
    rw [← Ideal.comap_comap, maximalIdeal_comap, comap_endChartCoordinate_maximalIdeal]
  have hcomapH : Ideal.comap φH (maximalIdeal φ.range) = Ideal.span {X} := by
    rw [← maximalIdeal_comap φ.range.subtype, Ideal.comap_comap]
    exact hcomapB
  obtain ⟨ψ, ⟨hψl, hψ⟩, -⟩ := (endTraitHenselization κ).2.2.2 φ.range φH hcomapH
  have heq : φ.range.subtype.comp ψ = ι :=
    ((endTraitHenselization κ).2.2.2 B φ₀ hcomapB).unique
      ⟨inferInstance, by rw [RingHom.comp_assoc, hψ]; rfl⟩ ⟨inferInstance, rfl⟩
  rw [← heq]
  exact (ψ r).2

variable [Finite κ]

-- Elaboration over the strict end ring, a subring of an intermediate field of a separable
-- closure, needs more heartbeats than the defaults.
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

/-- The cardinality of `κ` vanishes in the strict end ring. -/
theorem natCast_card_endStrictRing : ((Nat.card κ : ℕ) : endStrictRing κ) = 0 := by
  have := Fintype.ofFinite κ
  have h0 : ((Nat.card κ : ℕ) : κ) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero κ
  have := congrArg (fun c => endStrictRingHom κ (endConstantHom κ c)) h0
  simpa only [map_natCast, map_zero] using this

/-- An element `y` of the strict end ring with `y ^ (|κ| ^ d) = y`, `d > 0`, lies in the image
of every injection from a strictly henselian local ring. -/
theorem mem_range_of_pow_card_pow_eq_self {A : Type u} [CommRing A]
    [IsStrictlyHenselianLocalRing A] (φ : A →+* endStrictRing κ) (hφ : Function.Injective φ)
    {d : ℕ} (hd : 0 < d) {y : endStrictRing κ} (hy : y ^ (Nat.card κ ^ d) = y) :
    y ∈ φ.range := by
  have hcard1 : 1 < Nat.card κ := Finite.one_lt_card
  refine CommutativeAlgebra.mem_range_of_pow_eq_self φ (Nat.one_lt_pow hd.ne' hcard1) ?_ hy
  apply hφ
  rw [map_natCast, map_zero, Nat.cast_pow, natCast_card_endStrictRing, zero_pow hd.ne']

/-- The constants of the strict end ring lie in the image of every injection from a strictly
henselian local ring. -/
theorem strictConstantsHom_mem_range {A : Type u} [CommRing A]
    [IsStrictlyHenselianLocalRing A] (φ : A →+* endStrictRing κ) (hφ : Function.Injective φ)
    (c : endConstants κ) : strictConstantsHom κ c ∈ φ.range := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
    exact zero_mem φ.range
  obtain ⟨d, hd, hcd⟩ := endConstants_pow_eq_one κ c hc
  refine mem_range_of_pow_card_pow_eq_self φ hφ hd ?_
  rw [← map_pow]
  congr 1
  apply Subtype.ext
  have h1 : 1 ≤ Nat.card κ ^ d := Nat.one_le_pow _ _ Nat.card_pos
  rw [SubmonoidClass.coe_pow, ← Nat.sub_add_cancel h1, pow_succ, hcd, one_mul]

/-- The elements of `κ` lie in the image of every injection from a strictly henselian local
ring into the strict end ring. -/
theorem endStrictRingHom_endConstantHom_mem_range {A : Type u} [CommRing A]
    [IsStrictlyHenselianLocalRing A] (φ : A →+* endStrictRing κ) (hφ : Function.Injective φ)
    (c : κ) : endStrictRingHom κ (endConstantHom κ c) ∈ φ.range := by
  have := Fintype.ofFinite κ
  refine mem_range_of_pow_card_pow_eq_self φ hφ one_pos ?_
  rw [pow_one, ← map_pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- A local injection `φ : A → R^nr` from a strictly henselian local ring whose composite with a
map `k[x] → A` is the branch map `x ↦ a + t` is surjective. The constants of `R^nr` are roots
of polynomials `X ^ q - X`, so they come from `A`; then `t = (a + t) - a` and the constants of
`κ` lie in the image, hence so does the end ring (`mem_range_of_endChartCoordinate_mem_range`); and `R^nr` is
generated by the end ring and the constants (`endStrictRing_eq_closure`). -/
theorem surjective_of_comp_eq_branch {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    (φ : A →+* endStrictRing κ) (hφ : Function.Injective φ) [IsLocalHom φ] (τ : k[X] →+* A)
    (a : κ) (e : FourierEnd)
    (hτ : φ.comp τ = (endStrictRingHom κ).comp (Polynomial.eval₂RingHom
      ((endConstantHom κ).comp (algebraMap k κ)) (endConstantHom κ a + endUniformizer κ e))) :
    Function.Surjective φ := by
  have hκ := endStrictRingHom_endConstantHom_mem_range φ hφ
  have ht : strictUniformizer κ ∈ φ.range := by
    have hue : endStrictRingHom κ (endUniformizer κ e) = strictUniformizer κ := rfl
    have hX : φ (τ X) = endStrictRingHom κ (endConstantHom κ a) + strictUniformizer κ := by
      have h1 : φ (τ X) = endStrictRingHom κ (Polynomial.eval₂RingHom
          ((endConstantHom κ).comp (algebraMap k κ)) (endConstantHom κ a + endUniformizer κ e)
            X) :=
        RingHom.congr_fun hτ X
      rw [h1, coe_eval₂RingHom, eval₂_X, RingHom.map_add, hue]
    rw [← add_sub_cancel_left (endStrictRingHom κ (endConstantHom κ a)) (strictUniformizer κ),
      ← hX]
    exact sub_mem ⟨τ X, rfl⟩ (hκ a)
  have hr := mem_range_of_endChartCoordinate_mem_range (endStrictRingHom κ) φ hφ
    (endChartCoordinate_mem_of_mem (endStrictRingHom κ) φ.range hκ ht)
  intro y
  have hy : (y : endUnramifiedField κ) ∈ φ.range.map (endStrictRing κ).subtype := by
    refine (Subring.closure_le.2 ?_) (mem_closure κ y)
    rintro z (⟨r, rfl⟩ | hz)
    · exact ⟨endStrictRingHom κ r, hr r, rfl⟩
    · exact ⟨strictConstantsHom κ ⟨z, hz⟩, strictConstantsHom_mem_range φ hφ _, rfl⟩
  obtain ⟨w, hw, hwy⟩ := Subring.mem_map.1 hy
  obtain ⟨z, rfl⟩ := RingHom.mem_range.1 hw
  exact ⟨z, Subtype.ext hwy⟩

end Algebra

end Langlands.Henniart.Laumon
