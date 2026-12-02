import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FunctionFieldPoints
import Langlands.Correspondence.Laumon.CurveSemilocalRing
import Langlands.Correspondence.Laumon.EndPointCharts
import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.Correspondence.Laumon.TameCoverSurjectivity
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth

/-!
# The function field of the projective line in the Laurent series at `∞`

Let `k` be a field and `ℙ¹ = ProjectiveLine (Spec k)`. The end trait at `∞` (module `Traits`)
is `Spec (endRing k)`, where `endRing k` consists of the power series in `t` that lie in the
separable closure `endField k` of `k(t)` in `k((t))`; it maps to `ℙ¹` through the chart at `∞`
with coordinate `t = 1/x`, its closed point going to the point `∞` of `ℙ¹`. This module embeds
the function field of `ℙ¹` into `k((t))`:

* `infinityFunctionFieldHom k : K(ℙ¹) → endField k` extends the injective local homomorphism
  `endStalkHom k .infinity : 𝒪_{ℙ¹,∞} → endRing k` to fraction fields, and
  `infinityLaurentHom k` follows it by the inclusion `endField k ⊆ k((t))`;
* the point `Spec (endField k) → ℙ¹` of `infinityFunctionFieldHom k` is the punctured end at `∞`
  followed by the affine chart (`specMap_infinityFunctionFieldHom`);
* `infinityLaurentHom k` has dense range, as its image contains `k(t)`
  (`denseRange_infinityLaurentHom`);
* on an affine open `W ∋ ∞` of `ℙ¹`, a section `r` has `v(infinityLaurentHom k r) ≤ 1`, with
  `< 1` exactly when `r` lies in the prime ideal of `∞` (`valued_v_infinityLaurentHom_section`).

The last two are the hypotheses of `exists_placeCompletion_of_embedding` (module
`PlaceCompletionOfEmbedding`) for the place `∞` of `ℙ¹`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped WithZero

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "ℙ" => ProjectiveLine (Spec (CommRingCat.of k))

/-- The point at the end `∞` is closed in `ℙ¹`. -/
theorem isClosed_endProjectivePoint_infinity : IsClosed {endProjectivePoint k .infinity} := by
  rw [endProjectivePoint_infinity, ← ProjectiveLine.compl_opensRange_affineChart_eq_singleton]
  exact (ProjectiveLine.affineChart (Spec (.of k))).opensRange.isOpen.isClosed_compl

instance : IsDiscreteValuationRing ((ℙ).presheaf.stalk (endProjectivePoint k .infinity)) :=
  isDiscreteValuationRing_stalk k (isClosed_endProjectivePoint_infinity k)

/-- The end trait at `∞` induces an injective map of the local ring of `ℙ¹` at `∞` into the end
ring. -/
theorem endStalkHom_infinity_injective : Function.Injective (endStalkHom k .infinity) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hker : RingHom.ker (endStalkHom k .infinity) ≠ ⊥ := fun h ↦
    ha0 (by rw [← Ideal.mem_bot, ← h]; exact ha)
  have hprime : (RingHom.ker (endStalkHom k .infinity)).IsPrime := RingHom.ker_isPrime _
  have hmax : RingHom.ker (endStalkHom k .infinity) =
      maximalIdeal ((ℙ).presheaf.stalk (endProjectivePoint k .infinity)) :=
    IsLocalRing.eq_maximalIdeal (hprime.isMaximal hker)
  obtain ⟨b, hb, hbt⟩ := exists_endStalkHom_eq_endUniformizer k .infinity
  rw [← hmax, RingHom.mem_ker, hbt] at hb
  exact (irreducible_endUniformizer k .infinity).ne_zero hb

/-- The embedding of the function field of `ℙ¹` into the end field at `∞`: the extension of the
injective map `𝒪_{ℙ¹,∞} → endRing k → endField k` to the fraction field. -/
def infinityFunctionFieldHom : (ℙ).functionField →+* endField k :=
  IsFractionRing.lift (A := (ℙ).presheaf.stalk (endProjectivePoint k .infinity))
    (g := (algebraMap (endRing k) (endField k)).comp (endStalkHom k .infinity))
    ((IsFractionRing.injective (endRing k) (endField k)).comp
      (endStalkHom_infinity_injective k))

theorem infinityFunctionFieldHom_algebraMap
    (a : (ℙ).presheaf.stalk (endProjectivePoint k .infinity)) :
    infinityFunctionFieldHom k (algebraMap _ (ℙ).functionField a) =
      algebraMap (endRing k) (endField k) (endStalkHom k .infinity a) :=
  IsFractionRing.lift_algebraMap _ _

/-- The point `Spec (endField k) → ℙ¹` of the local ring at `∞` through the end ring is the
punctured end at `∞` followed by the affine chart. -/
theorem specMap_endStalkHom_comp_fromSpecStalk :
    Spec.map (CommRingCat.ofHom ((endRing k).subtype.comp (endStalkHom k .infinity))) ≫
        (ℙ).fromSpecStalk (endProjectivePoint k .infinity) =
      puncturedEndToLine k .infinity ≫ ProjectiveLine.affineChart (Spec (CommRingCat.of k)) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  change puncturedEndToTrait k .infinity ≫ endTraitToProjectiveLine k .infinity = _
  rw [puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity, puncturedEndToGm,
    IsOpenImmersion.lift_fac_assoc]

/-- The point `Spec (endField k) → ℙ¹` of `infinityFunctionFieldHom` is the punctured end at `∞`
followed by the affine chart. -/
theorem specMap_infinityFunctionFieldHom :
    Spec.map (CommRingCat.ofHom (infinityFunctionFieldHom k)) ≫
        (ℙ).fromSpecStalk (genericPoint ℙ) =
      puncturedEndToLine k .infinity ≫ ProjectiveLine.affineChart (Spec (CommRingCat.of k)) := by
  rw [specMap_comp_fromSpecStalk_genericPoint _ (endProjectivePoint k .infinity)]
  have h : (infinityFunctionFieldHom k).comp
      (algebraMap ((ℙ).presheaf.stalk (endProjectivePoint k .infinity)) (ℙ).functionField) =
      (endRing k).subtype.comp (endStalkHom k .infinity) :=
    RingHom.ext (infinityFunctionFieldHom_algebraMap k)
  rw [h, specMap_endStalkHom_comp_fromSpecStalk]

/-- The end ring map sends the germ at `∞` of a constant to the constant. -/
theorem endStalkHom_germ_constant (c : k) :
    ((endStalkHom k .infinity ((ℙ).presheaf.germ ⊤ (endProjectivePoint k .infinity) trivial
      ((ℙ ↘ Spec (CommRingCat.of k)).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) :
        endRing k) : endField k) = ((endConstantHom k c : endRing k) : endField k) := by
  have h := pointRingHom_specMap_comp_fromSpecStalk (endProjectivePoint k .infinity)
    ((endRing k).subtype.comp (endStalkHom k .infinity))
    ((ℙ ↘ Spec (CommRingCat.of k)).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
  rw [pointRingHom_appTop_ΓSpecIso_inv, specMap_endStalkHom_comp_fromSpecStalk, Category.assoc, ProjectiveLine.affineChart_over, puncturedEndToLine_comp_over,
    Spec.preimage_map] at h
  exact h.symm

/-- The embedding `K(ℙ¹) → k((t))` at `∞`: `infinityFunctionFieldHom` followed by the inclusion of
the end field into the Laurent series. -/
def infinityLaurentHom : (ℙ).functionField →+* LaurentSeries k :=
  (algebraMap (endField k) (LaurentSeries k)).comp (infinityFunctionFieldHom k)

theorem infinityLaurentHom_algebraMap
    (a : (ℙ).presheaf.stalk (endProjectivePoint k .infinity)) :
    infinityLaurentHom k (algebraMap _ (ℙ).functionField a) =
      HahnSeries.ofPowerSeries ℤ k (endPowerSeriesHom k (endStalkHom k .infinity a)) := by
  rw [infinityLaurentHom, RingHom.comp_apply, infinityFunctionFieldHom_algebraMap]
  exact congr($(algebraMap_comp_subtype_endRing k) (endStalkHom k .infinity a))

/-- The rational functions lie in the image of `infinityLaurentHom`. -/
theorem exists_infinityLaurentHom_eq (f : RatFunc k) :
    ∃ a, infinityLaurentHom k a = algebraMap (RatFunc k) (LaurentSeries k) f := by
  let S : Subfield (RatFunc k) :=
    (infinityLaurentHom k).fieldRange.comap (algebraMap (RatFunc k) (LaurentSeries k))
  have hS (g : RatFunc k) : g ∈ S ↔ ∃ a, infinityLaurentHom k a =
      algebraMap (RatFunc k) (LaurentSeries k) g := Iff.rfl
  have hval (g : RatFunc k) : ((algebraMap (RatFunc k) (endField k) g : endField k) :
      LaurentSeries k) = algebraMap (RatFunc k) (LaurentSeries k) g := rfl
  have hC (c : k) : algebraMap k (RatFunc k) c ∈ S := by
    rw [hS]
    refine ⟨algebraMap _ (ℙ).functionField ((ℙ).presheaf.germ ⊤ (endProjectivePoint k .infinity)
      trivial ((ℙ ↘ Spec (CommRingCat.of k)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))), ?_⟩
    rw [infinityLaurentHom, RingHom.comp_apply, infinityFunctionFieldHom_algebraMap]
    change (((endStalkHom k .infinity _ : endRing k) : endField k) : LaurentSeries k) = _
    rw [endStalkHom_germ_constant]
    exact hval _
  have hX : RatFunc.X ∈ S := by
    rw [hS]
    obtain ⟨b, -, hb⟩ := exists_endStalkHom_eq_endUniformizer k .infinity
    refine ⟨algebraMap _ (ℙ).functionField b, ?_⟩
    rw [infinityLaurentHom, RingHom.comp_apply, infinityFunctionFieldHom_algebraMap]
    change (((endStalkHom k .infinity b : endRing k) : endField k) : LaurentSeries k) = _
    rw [hb]
    exact hval _
  have hpoly (P : Polynomial k) : algebraMap (Polynomial k) (RatFunc k) P ∈ S := by
    induction P using Polynomial.induction_on with
    | C c => rw [RatFunc.algebraMap_C]; exact hC c
    | add P Q hP hQ => rw [map_add]; exact S.add_mem hP hQ
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact S.mul_mem h hX
  rw [← hS, ← RatFunc.num_div_denom f]
  exact S.div_mem (hpoly _) (hpoly _)

/-- `infinityLaurentHom` has dense range. -/
theorem denseRange_infinityLaurentHom : DenseRange (infinityLaurentHom k) := by
  refine Dense.mono ?_ (LaurentSeries.coe_range_dense (K := k))
  rintro _ ⟨f, rfl⟩
  exact exists_infinityLaurentHom_eq k f

/-- A power series has valuation at most one in the Laurent series. -/
theorem valued_v_ofPowerSeries_le_one (q : PowerSeries k) :
    Valued.v (HahnSeries.ofPowerSeries ℤ k q : LaurentSeries k) ≤ (1 : ℤᵐ⁰) :=
  (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨q, rfl⟩

/-- A power series has valuation less than one in the Laurent series exactly when its constant
coefficient vanishes. -/
theorem valued_v_ofPowerSeries_lt_one_iff (q : PowerSeries k) :
    Valued.v (HahnSeries.ofPowerSeries ℤ k q : LaurentSeries k) < (1 : ℤᵐ⁰) ↔
      PowerSeries.constantCoeff q = 0 := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨u, rfl⟩ : IsUnit q :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
    have h1 : Valued.v (HahnSeries.ofPowerSeries ℤ k (u : PowerSeries k) : LaurentSeries k) *
        Valued.v (HahnSeries.ofPowerSeries ℤ k (↑u⁻¹ : PowerSeries k) : LaurentSeries k) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    have h2 := (mul_le_of_le_one_right zero_le
      (valued_v_ofPowerSeries_le_one k (↑u⁻¹ : PowerSeries k))).trans_lt h
    rw [h1] at h2
    exact lt_irrefl _ h2
  · intro h
    obtain ⟨q', rfl⟩ := PowerSeries.X_dvd_iff.mpr h
    rw [map_mul, map_mul]
    have hX : Valued.v (HahnSeries.ofPowerSeries ℤ k PowerSeries.X : LaurentSeries k) < 1 := by
      have := LaurentSeries.valuation_X_pow k 1
      rw [pow_one] at this
      change Valued.v (((PowerSeries.X : PowerSeries k) : LaurentSeries k)) < 1
      rw [this, WithZero.exp_lt_one_iff]
      norm_num
    exact (mul_le_of_le_one_right zero_le (valued_v_ofPowerSeries_le_one k q')).trans_lt hX

/-- On an affine open `W` of `ℙ¹` containing `∞`, a section `r` has `v(α r) ≤ 1` for the
embedding `α = infinityLaurentHom k`, with `v(α r) < 1` exactly when `r` lies in the prime ideal
of `∞`. -/
theorem valued_v_infinityLaurentHom_section {W : (ℙ).Opens} [Nonempty W] (hW : IsAffineOpen W)
    (hinf : endProjectivePoint k .infinity ∈ W) (r : Γ(ℙ, W)) :
    Valued.v (infinityLaurentHom k (algebraMap Γ(ℙ, W) (ℙ).functionField r)) ≤ (1 : ℤᵐ⁰) ∧
      (Valued.v (infinityLaurentHom k (algebraMap Γ(ℙ, W) (ℙ).functionField r)) < (1 : ℤᵐ⁰) ↔
        r ∈ (hW.primeIdealOf ⟨_, hinf⟩).asIdeal) := by
  have hr : algebraMap Γ(ℙ, W) (ℙ).functionField r =
      algebraMap _ (ℙ).functionField ((ℙ).presheaf.germ W _ hinf r) :=
    (Scheme.algebraMap_germ_eq_germToFunctionField ℙ hinf r).symm
  rw [hr, infinityLaurentHom_algebraMap, valued_v_ofPowerSeries_lt_one_iff,
    ← mem_maximalIdeal_endRing_iff, mem_maximalIdeal, mem_nonunits_iff,
    isUnit_map_iff (endStalkHom k .infinity)]
  refine ⟨valued_v_ofPowerSeries_le_one k _, ?_⟩
  let := (ℙ).presheaf.algebra_section_stalk ⟨_, hinf⟩
  have := hW.isLocalization_stalk ⟨_, hinf⟩
  have h := IsLocalization.AtPrime.isUnit_to_map_iff
    ((ℙ).presheaf.stalk (endProjectivePoint k .infinity)) (hW.primeIdealOf ⟨_, hinf⟩).asIdeal r
  change IsUnit (algebraMap _ _ r) ↔ _ at h
  rw [show algebraMap Γ(ℙ, W) ((ℙ).presheaf.stalk (endProjectivePoint k .infinity)) r =
    (ℙ).presheaf.germ W _ hinf r from rfl] at h
  rw [h]
  simp [Ideal.primeCompl]

end Langlands.Henniart.Laumon
