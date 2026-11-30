import Langlands.Correspondence.Laumon.TameCoverFibres
import Langlands.Correspondence.Laumon.EndRingDvr

/-!
# The local rings of the projective line at the ends

The end trait `Spec (endRing κ) → ℙ¹` at an end `e` sends its closed point to
`endProjectivePoint κ e` and induces the local homomorphism
`endStalkHom κ e : 𝒪_{ℙ¹, e} → endRing κ`
(`Scheme.stalkClosedPointTo`). This module shows that a uniformizer of `𝒪_{ℙ¹, e}` maps to the
uniformizer `t` (`exists_endStalkHom_eq_endUniformizer`, `not_map_maximalIdeal_le_sq`), that the
end field is the fraction field of the end ring (`isFractionRing_endRing`,
`mem_endRing_of_isIntegral`), and that every point of `ℙ¹` lies on `𝔾_m` or is the point of the
end `0` or of the end `∞` (`mem_range_or_eq_endProjectivePoint`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing

namespace Langlands.Henniart.Laumon

variable (κ : Type u) [Field κ]

/-- The point of `ℙ¹` at the end `e`: the image of the closed point of the end trait. -/
abbrev endProjectivePoint (e : FourierEnd) : ProjectiveLine (Spec (.of κ)) :=
  endTraitToProjectiveLine κ e (closedPoint (endRing κ))

/-- The local homomorphism `𝒪_{ℙ¹, e} → endRing κ` induced by the end trait. -/
abbrev endStalkHom (e : FourierEnd) :
    (ProjectiveLine (Spec (.of κ))).presheaf.stalk (endProjectivePoint κ e) →+* endRing κ :=
  (Scheme.stalkClosedPointTo (endTraitToProjectiveLine κ e)).hom

/-- Germs of global sections along a composite `Spec R → X → Y`, for a local ring `R`. -/
theorem germ_top_stalkClosedPointTo_comp {R : CommRingCat.{u}} [IsLocalRing R] {X Y : Scheme.{u}}
    (f : Spec R ⟶ X) (g : X ⟶ Y) :
    Y.presheaf.germ ⊤ ((f ≫ g) (closedPoint R)) trivial ≫ Scheme.stalkClosedPointTo (f ≫ g) =
      g.appTop ≫ X.presheaf.germ ⊤ (f (closedPoint R)) trivial ≫
        Scheme.stalkClosedPointTo f := by
  rw [Scheme.stalkClosedPointTo_comp]
  exact Scheme.Hom.germ_stalkMap_assoc g ⊤ (f (closedPoint R)) trivial _

/-- The chart coordinate of the affine line takes the value `t` at the closed point of the end
trait. -/
theorem stalkClosedPointTo_endTraitToChart_germ (e : FourierEnd) :
    (Scheme.stalkClosedPointTo (endTraitToChart κ e)).hom
      ((affineLine κ).presheaf.germ ⊤ _ trivial (lineCoordinate κ)) = endUniformizer κ e := by
  have key : (affineLine κ).presheaf.germ ⊤ _ trivial ≫
      Scheme.stalkClosedPointTo (endTraitToChart κ e) =
      (affineLine.isoSpecPolynomial κ).inv.appTop ≫ (Scheme.ΓSpecIso _).hom ≫
        CommRingCat.ofHom (endChartCoordinate κ e) := by
    rw [endTraitToChart, germ_top_stalkClosedPointTo_comp]
    exact congr(_ ≫ $(Scheme.germ_stalkClosedPointTo_Spec
      (CommRingCat.ofHom (endChartCoordinate κ e))))
  have h := congr($key (lineCoordinate κ))
  refine h.trans ?_
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, isoSpecPolynomial_inv_appTop_lineCoordinate,
    Iso.inv_hom_id_apply]
  change endChartCoordinate κ e X = _
  rw [endChartCoordinate, coe_eval₂RingHom, eval₂_X]

/-- The chart at infinity of `ℙ¹` is an open immersion. -/
instance isOpenImmersion_infinityChart (S : Scheme.{u}) : IsOpenImmersion (infinityChart S) := by
  unfold infinityChart
  infer_instance

/-- The library's chart at infinity is weil-conjectures's `ProjectiveLine.infinityChart`. -/
theorem infinityChart_eq (S : Scheme.{u}) : infinityChart S = ProjectiveLine.infinityChart S :=
  rfl

/-- For an open immersion `c` out of the affine line, some element of the local ring at the
image of the end point maps to the uniformizer `t` under the end trait followed by `c`. -/
theorem exists_stalkClosedPointTo_comp_eq (e : FourierEnd) {Z : Scheme.{u}}
    (c : affineLine κ ⟶ Z) [IsOpenImmersion c] :
    ∃ a, (Scheme.stalkClosedPointTo (endTraitToChart κ e ≫ c)).hom a = endUniformizer κ e := by
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (c.stalkMap (endTraitToChart κ e (closedPoint (endRing κ))))).2
    ((affineLine κ).presheaf.germ ⊤ _ trivial (lineCoordinate κ))
  refine ⟨a, ?_⟩
  rw [Scheme.stalkClosedPointTo_comp]
  change (Scheme.stalkClosedPointTo (endTraitToChart κ e)).hom (c.stalkMap _ a) = _
  rw [ha]
  exact stalkClosedPointTo_endTraitToChart_germ κ e

/-- **The end trait maps a uniformizer to the uniformizer.** Some element of the maximal ideal of
the local ring of `ℙ¹` at the end `e` maps to `t` under `endStalkHom κ e`. -/
theorem exists_endStalkHom_eq_endUniformizer (e : FourierEnd) :
    ∃ a ∈ maximalIdeal ((ProjectiveLine (Spec (.of κ))).presheaf.stalk (endProjectivePoint κ e)),
      endStalkHom κ e a = endUniformizer κ e := by
  obtain ⟨a, ha⟩ : ∃ a, endStalkHom κ e a = endUniformizer κ e := by
    cases e
    · exact exists_stalkClosedPointTo_comp_eq κ .zero (ProjectiveLine.affineChart _)
    · exact exists_stalkClosedPointTo_comp_eq κ .infinity (infinityChart _)
    · exact exists_stalkClosedPointTo_comp_eq κ .dualZero (ProjectiveLine.affineChart _)
    · exact exists_stalkClosedPointTo_comp_eq κ .dualInfinity (infinityChart _)
  refine ⟨a, ?_, ha⟩
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (endStalkHom κ e), ha]
  exact (irreducible_endUniformizer κ e).not_isUnit

/-- The image of the maximal ideal of the local ring of `ℙ¹` at the end `e` is not contained in
the square of the maximal ideal of the end ring. -/
theorem not_map_maximalIdeal_le_sq (e : FourierEnd) :
    ¬ (maximalIdeal ((ProjectiveLine (Spec (.of κ))).presheaf.stalk
        (endProjectivePoint κ e))).map (endStalkHom κ e) ≤ maximalIdeal (endRing κ) ^ 2 := by
  obtain ⟨a, ha, hat⟩ := exists_endStalkHom_eq_endUniformizer κ e
  intro h
  have ht : endUniformizer κ e ∈ maximalIdeal (endRing κ) ^ 2 :=
    h (hat ▸ Ideal.mem_map_of_mem _ ha)
  have hirr := irreducible_endUniformizer κ e
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at ht
  obtain ⟨c, hc⟩ := ht
  apply hirr.not_isUnit
  have hne : endUniformizer κ e ≠ 0 := hirr.ne_zero
  have : endUniformizer κ e * (endUniformizer κ e * c) = endUniformizer κ e * 1 := by
    rw [mul_one, ← mul_assoc, ← pow_two, ← hc]
  exact isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀ hne this⟩

/-- A Laurent series of nonnegative order is a power series. -/
theorem exists_ofPowerSeries_eq_of_order_nonneg {w : LaurentSeries κ} (hw : 0 ≤ w.order) :
    ∃ p : PowerSeries κ, HahnSeries.ofPowerSeries ℤ κ p = w :=
  ⟨PowerSeries.X ^ w.order.toNat * w.powerSeriesPart,
    LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg hw)⟩

/-- The end ring as a subring of the end field: Mathlib's `Algebra.ofSubsemiring`, named here
because instance search does not find it quickly. -/
instance (priority := 1100) endRingAlgebra : Algebra (endRing κ) (endField κ) :=
  Algebra.ofSubsemiring (endRing κ)

/-- **The end field is the fraction field of the end ring**: every `z` is `(t ^ N z) / t ^ N`
with `t ^ N z` a power series for `N` large. -/
instance isFractionRing_endRing : IsFractionRing (endRing κ) (endField κ) := by
  have ht : ((endUniformizer κ .zero : endRing κ) : endField κ) ≠ 0 := by
    intro h
    apply RatFunc.X_ne_zero (K := κ)
    apply (algebraMap (RatFunc κ) (endField κ)).injective
    rw [map_zero]
    exact h
  refine (isLocalization_iff _ _).mpr ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} h ↦ ⟨1, ?_⟩⟩
  · refine IsUnit.mk0 _ fun h ↦ nonZeroDivisors.coe_ne_zero y ?_
    exact Subtype.val_injective h
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 ≤ (N : ℤ) + (z : LaurentSeries κ).order :=
      ⟨(-(z : LaurentSeries κ).order).toNat, by omega⟩
    have hmem : ((endUniformizer κ .zero : endRing κ) : endField κ) ^ N * z ∈ endRing κ := by
      by_cases hz : z = 0
      · rw [hz, mul_zero]
        exact zero_mem _
      have hz' : (z : LaurentSeries κ) ≠ 0 := fun h ↦ hz (Subtype.ext h)
      have ht1 : (((endUniformizer κ .zero : endRing κ) : endField κ) : LaurentSeries κ) =
          HahnSeries.single 1 1 := by
        rw [← HahnSeries.ofPowerSeries_X, ← algebraMap_ratFunc_X]
        rfl
      have hcoe : (((((endUniformizer κ .zero : endRing κ) : endField κ) ^ N * z : endField κ)) :
          LaurentSeries κ) = HahnSeries.single (N : ℤ) 1 * (z : LaurentSeries κ) := by
        rw [IntermediateField.coe_mul, IntermediateField.coe_pow, ht1, HahnSeries.single_pow,
          one_pow, nsmul_eq_mul, mul_one]
      rw [mem_endRing_iff, hcoe]
      apply exists_ofPowerSeries_eq_of_order_nonneg
      rw [HahnSeries.order_single_mul_of_isRegular isRegular_one hz']
      exact hN
    refine ⟨(⟨_, hmem⟩, ⟨endUniformizer κ .zero ^ N,
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero N fun h ↦ ht (congrArg Subtype.val h))⟩), ?_⟩
    change z * ((endUniformizer κ .zero ^ N : endRing κ) : endField κ) =
      ((endUniformizer κ .zero : endRing κ) : endField κ) ^ N * z
    rw [SubmonoidClass.coe_pow, mul_comm]
  · rw [Subtype.val_injective h]

/-- An element of the end field integral over the end ring lies in the end ring (a discrete
valuation ring is integrally closed). -/
theorem mem_endRing_of_isIntegral {c : endField κ} (hc : _root_.IsIntegral (endRing κ) c) :
    c ∈ endRing κ := by
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hc
  exact b.2

/-- The closed point of the end trait does not lie on `𝔾_m` in the chart: the chart coordinate
takes the value `t` there, which is not a unit. -/
theorem endTraitToChart_closedPoint_not_mem_basicOpen (e : FourierEnd) :
    endTraitToChart κ e (closedPoint (endRing κ)) ∉
      (affineLine κ).basicOpen (lineCoordinate κ) := by
  intro h
  rw [Scheme.mem_basicOpen _ _ _ (show _ ∈ (⊤ : (affineLine κ).Opens) from trivial)] at h
  have := h.map (Scheme.stalkClosedPointTo (endTraitToChart κ e)).hom
  rw [stalkClosedPointTo_endTraitToChart_germ] at this
  exact (irreducible_endUniformizer κ e).not_isUnit this

/-- The point of `ℙ¹` at the end `∞` is the point at infinity `[1 : 0]`. -/
theorem endProjectivePoint_infinity :
    endProjectivePoint κ .infinity =
      ProjectiveLine.infinity (Spec (.of κ)) (closedPoint κ) := by
  have hnot : endProjectivePoint κ .infinity ∉
      ((ProjectiveLine.affineChart (Spec (.of κ))).opensRange :
        Set (ProjectiveLine (Spec (.of κ)))) := by
    intro h
    have h' : endTraitToChart κ .infinity (closedPoint (endRing κ)) ∈
        ProjectiveLine.infinityChart (Spec (.of κ)) ⁻¹ᵁ
          (ProjectiveLine.affineChart (Spec (.of κ))).opensRange := h
    rw [ProjectiveLine.infinityChart_preimage_opensRange_affineChart] at h'
    exact endTraitToChart_closedPoint_not_mem_basicOpen κ .infinity h'
  have := ProjectiveLine.compl_opensRange_affineChart_eq_singleton κ
  rw [Set.ext_iff] at this
  exact (this _).mp hnot

/-- Two points of the affine line outside `𝔾_m` are equal: both correspond to the maximal ideal
`(X)` of `κ[X]`. -/
theorem eq_of_not_mem_basicOpen {w w' : affineLine κ}
    (hw : w ∉ (affineLine κ).basicOpen (lineCoordinate κ))
    (hw' : w' ∉ (affineLine κ).basicOpen (lineCoordinate κ)) : w = w' := by
  have hinv : ∀ v, (affineLine.isoSpecPolynomial κ).inv
      ((affineLine.isoSpecPolynomial κ).hom v) = v := fun v ↦ by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have : (Ideal.span {(X : κ[X])}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hmax : (Ideal.span {(X : κ[X])}).IsMaximal :=
    IsPrime.to_maximal_ideal (by simp [Polynomial.X_ne_zero])
  have key : ∀ z : Spec (.of κ[X]), (X : κ[X]) ∈ z.asIdeal → z.asIdeal = Ideal.span {X} :=
    fun z hz ↦ (hmax.eq_of_le z.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hz)).symm
  rw [← hinv w, affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff, not_not] at hw
  rw [← hinv w', affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff, not_not] at hw'
  rw [← hinv w, ← hinv w']
  congr 1
  exact PrimeSpectrum.ext ((key _ hw).trans (key _ hw').symm)

/-- A point of the affine line outside `𝔾_m` is the point of the end `0` of the chart. -/
theorem eq_endTraitToChart_zero_of_not_mem_basicOpen {w : affineLine κ}
    (hw : w ∉ (affineLine κ).basicOpen (lineCoordinate κ)) :
    w = endTraitToChart κ .zero (closedPoint (endRing κ)) :=
  eq_of_not_mem_basicOpen κ hw (endTraitToChart_closedPoint_not_mem_basicOpen κ .zero)

/-- **`ℙ¹` is `𝔾_m` with the two ends.** Every point of `ℙ¹` lies on `𝔾_m` (embedded by the
affine chart) or is the point of the end `0` or of the end `∞`. -/
theorem mem_range_or_eq_endProjectivePoint (z : ProjectiveLine (Spec (.of κ))) :
    z ∈ Set.range ((gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ))) ∨
      z = endProjectivePoint κ .zero ∨ z = endProjectivePoint κ .infinity := by
  by_cases hz : z ∈ ((ProjectiveLine.affineChart (Spec (.of κ))).opensRange :
      Set (ProjectiveLine (Spec (.of κ))))
  · obtain ⟨w, rfl⟩ := hz
    by_cases hw : w ∈ (affineLine κ).basicOpen (lineCoordinate κ)
    · left
      exact ⟨⟨w, hw⟩, rfl⟩
    · right; left
      rw [eq_endTraitToChart_zero_of_not_mem_basicOpen κ hw]
      rfl
  · right; right
    rw [endProjectivePoint_infinity]
    exact (Set.ext_iff.mp (ProjectiveLine.compl_opensRange_affineChart_eq_singleton κ) z).mp hz

end Langlands.Henniart.Laumon
