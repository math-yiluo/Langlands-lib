import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueFiniteEquivariance
import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors

/-! # Finite right translations of flat sections -/

noncomputable section

set_option autoImplicit false

open NumberField Set Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open scoped ContDiff NNReal

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Place" => NumberField.InfinitePlace K

private theorem kpAdelicGLEval_inr_eq_one_of_mem_kpFiniteAdelicCover
    (h : kpFiniteAdelicCover D) (v : Place) :
    kpAdelicGLEval r (.inr v) (p h) = 1 := by
  have hh : AdelicGL.infinite K r (p h) = 1 := h.property
  apply Units.ext
  ext i j
  rw [kpAdelicGLEval_apply_val, Units.val_one]
  change (AdelicGL.infinite K r (p h)).val i j v = (1 : Matrix (Fin r) (Fin r) v.Completion) i j
  rw [hh, Units.val_one]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> rfl

/-- Every element of the finite cover commutes with the image of the complex lift. -/
theorem kpAdelicComplexLift_commute_kpFiniteAdelicCover (j : KPComplexPlaceLiftFamily D)
    (x : Place → GeneralLinear r ℂ) (h : kpFiniteAdelicCover D) :
    Commute (kpAdelicComplexLift D j x) (h : E) := by
  obtain ⟨y, hy⟩ := D.coverMap_surjective (h : E)
  have hc : Commute (kpComplexLiftFamily D j x) y := by
    apply RestrictedProduct.ext
    rintro (v | v)
    · change kpComplexLiftFamily D j x (.inl v) * y (.inl v) =
        y (.inl v) * kpComplexLiftFamily D j x (.inl v)
      rw [kpComplexLiftFamily_inl, one_mul, mul_one]
    · have hright : (y (.inr v)).right = 1 := by
        rw [← kpAdelicGLEval_projection_coverMap, hy]
        exact kpAdelicGLEval_inr_eq_one_of_mem_kpFiniteAdelicCover D h v
      have hcentral : y (.inr v) ∈ Subgroup.center (D.localCocycle (.inr v)).Extension := by
        have heq : y (.inr v) = inl (D.localCocycle (.inr v)) (y (.inr v)).left :=
          NormalizedTwoCocycle.Extension.ext rfl hright
        rw [heq]
        exact CentralTwoCocycle.inl_mem_center _ _
      exact Subgroup.mem_center_iff.mp hcentral _
  simpa only [coverMap_kpComplexLiftFamily_apply, hy] using hc.map D.coverMap

private theorem iwasawaHeightIncrement_mul_kpAdelicComplexLift (j : KPComplexPlaceLiftFamily D)
    (x : Place → GeneralLinear r ℂ) (h : kpFiniteAdelicCover D) (g : AdelicGL K r) :
    iwasawaHeightIncrement (p h) (g * p (kpAdelicComplexLift D j x)) =
      iwasawaHeightIncrement (p h) g := by
  let e := kpPlaceSetIdempotent (kpArchimedeanPlaces K)
  have he : e * e = e := kpPlaceSetIdempotent_mul_self _
  let R := idempotentRestrict e he (n := r)
  let R' := idempotentRestrict (1 - e) (one_sub_idempotent he) (n := r)
  have ha : R (p h) = 1 := by
    apply kpAdelicGL_ext
    rintro (v | v)
    · rw [map_one, kpAdelicGLEval_idempotentRestrict_of_eval_eq_zero _
        (kpAdeleEval_kpPlaceSetIdempotent_of_notMem (inl_notMem_kpArchimedeanPlaces v))]
    · rw [map_one, kpAdelicGLEval_idempotentRestrict_of_eval_eq_one _
        (kpAdeleEval_kpPlaceSetIdempotent_of_mem (inr_mem_kpArchimedeanPlaces v))]
      exact kpAdelicGLEval_inr_eq_one_of_mem_kpFiniteAdelicCover D h v
  let b := p (kpAdelicComplexLift D j x)
  have hb : R' b = 1 := by
    apply kpAdelicGL_ext
    rintro (v | v)
    · rw [map_one, kpAdelicGLEval_idempotentRestrict_of_eval_eq_one _
        (kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_notMem (inl_notMem_kpArchimedeanPlaces v))]
      change kpAdelicGLEval r (.inl v) (p (kpAdelicComplexLift D j x)) = 1
      rw [← coverMap_kpComplexLiftFamily_apply, kpAdelicGLEval_projection_coverMap,
        kpComplexLiftFamily_inl]
      rfl
    · rw [map_one, kpAdelicGLEval_idempotentRestrict_of_eval_eq_zero _
        (kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_mem (inr_mem_kpArchimedeanPlaces v))]
  have hlog (i : Fin r) (y : AdelicGL K r) :
      Real.log (((iwasawaNorm K r i y : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      Real.log (((iwasawaNorm K r i (R y) : ℝ≥0ˣ) : ℝ≥0) : ℝ) +
        Real.log (((iwasawaNorm K r i (R' y) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
    have hsplit : iwasawaNorm K r i y = iwasawaNorm K r i (R y) * iwasawaNorm K r i (R' y) :=
      iwasawaNorm_eq_mul_idempotentRestrict e he
        (kpPlaceSetIdempotent_fst (inr_mem_kpArchimedeanPlaces (K := K)))
        (kpPlaceSetIdempotent_snd_mem _) i y
    rw [hsplit, Units.val_mul, NNReal.coe_mul,
      Real.log_mul (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
        (NNReal.coe_ne_zero.mpr (Units.ne_zero _))]
  funext i
  change iwasawaHeightIncrement (p h) (g * b) i = iwasawaHeightIncrement (p h) g i
  unfold iwasawaHeightIncrement
  rw [hlog i (g * b * p h), hlog i (g * b), hlog i (g * p h), hlog i g]
  simp only [map_mul, ha, hb, mul_one]
  ring

/-- A finite right translate followed by a multiplier in the height increment preserves the
complex factors of a factored section. The finite factor changes by the same height profile
and right translation on the finite cover. -/
theorem IsKPComplexSectionFactorization.heightProfile_finiteRightTranslate
    {j : KPComplexPlaceLiftFamily D} {f : E → ℂ} {G : kpFiniteAdelicCover D → ℂ}
    {F : Place → GeneralLinear r ℂ → ℂ} (hf : IsKPComplexSectionFactorization D j f G F)
    (h : kpFiniteAdelicCover D) (χ : (Fin r → ℝ) → ℂ) :
    IsKPComplexSectionFactorization D j
      (fun x => χ (iwasawaHeightIncrement (p h) (p x)) * f (x * h))
      (fun g => χ (iwasawaHeightIncrement (p h) (p g)) * G (g * h)) F := by
  intro g x
  change χ (iwasawaHeightIncrement (p h) (p ((g : E) * kpAdelicComplexLift D j x))) *
      f (((g : E) * kpAdelicComplexLift D j x) * h) =
    (χ (iwasawaHeightIncrement (p h) (p g)) * G (g * h)) * ∏ v, F v (x v)
  rw [map_mul, iwasawaHeightIncrement_mul_kpAdelicComplexLift D j x h, mul_assoc,
    (kpAdelicComplexLift_commute_kpFiniteAdelicCover D j x h).eq, ← mul_assoc]
  change _ * f (((g * h : kpFiniteAdelicCover D) : E) * kpAdelicComplexLift D j x) = _
  rw [hf, mul_assoc]

/-- The right translate of a flat family by a finite cover element is a finite linear combination
of flat families. Each base vector is the right translate of the original base vector
multiplied by a smooth profile in the Iwasawa height increment. -/
theorem exists_flatBorelFamily_finiteRightTranslation (h : kpFiniteAdelicCover D) :
    ∃ T : Finset (Fin r → ℝ), ∃ χ : (Fin r → ℝ) → (Fin r → ℝ) → ℂ,
      (∀ s, ContDiff ℝ ∞ (χ s)) ∧ ∀ (f : E → ℂ) (ν : Fin r → ℂ) (x : E),
        flatBorelFamily p f ν (x * h) =
          ∑ s ∈ T, Complex.exp (∑ i, (s i : ℂ) * ν i) *
            flatBorelFamily p (fun y => χ s (iwasawaHeightIncrement (p h) (p y)) * f (y * h)) ν x := by
  classical
  have hh : AdelicGL.infinite K r (p h) = 1 := h.property
  have hfin := finite_range_iwasawaHeightIncrement hh
  let T := hfin.toFinset
  have hmem (x : E) : iwasawaHeightIncrement (p h) (p x) ∈ T :=
    hfin.mem_toFinset.mpr (mem_range_self _)
  choose χ hχ using fun s => exists_contDiff_interpolation T s
  refine ⟨T, χ, fun s => (hχ s).1, fun f ν x => ?_⟩
  let a (s : Fin r → ℝ) := Complex.exp (∑ i, (s i : ℂ) * ν i)
  have hsum : ∑ s ∈ T, a s * χ s (iwasawaHeightIncrement (p h) (p x)) =
      a (iwasawaHeightIncrement (p h) (p x)) := by
    rw [Finset.sum_eq_single (iwasawaHeightIncrement (p h) (p x))
      (fun s _ hne => by rw [(hχ s).2.2 _ (hmem x) (Ne.symm hne), mul_zero])
      (fun hn => absurd (hmem x) hn), (hχ _).2.1, mul_one]
  simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul,
    borelIwasawaHeightCharacter_mul_right,
    show Complex.exp (∑ i, (iwasawaHeightIncrement (p h) (p x) i : ℂ) * ν i) =
      ∑ s ∈ T, a s * χ s (iwasawaHeightIncrement (p h) (p x)) from hsum.symm,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

end Langlands.KazhdanPatterson
