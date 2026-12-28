import Langlands.Endoscopy.EllipticSL2.RealProductTruncation

/-! # Scalar changes of a principal lift outside a finite set -/

noncomputable section
open scoped QuadraticAlgebra NumberField
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {d : K}

theorem finiteProduct_norm (x : (Extension d)ˣ) :
    (finiteProduct x : ℂ) =
      ((|(Algebra.norm ℚ (Algebra.norm K x.val) : ℝ)|⁻¹ : ℝ) : ℂ) := by
  let N := Algebra.norm K x.val
  let V := fun v : FinitePlace K => NumberField.FinitePlace.equivHeightOneSpectrum.symm v N
  have hV : V.HasFiniteMulSupport := by
    change (Function.mulSupport ((fun v : NumberField.FinitePlace K => v N) ∘
      NumberField.FinitePlace.equivHeightOneSpectrum.symm)).Finite
    rw [Function.mulSupport_comp_eq_preimage]
    exact (NumberField.FinitePlace.hasFiniteMulSupport (norm_ne_zero x)).preimage
      (Equiv.injective _).injOn
  have hv : (∏ᶠ v, V v) = ∏ᶠ v : NumberField.FinitePlace K, v N :=
    finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : NumberField.FinitePlace K => v N)
  have hf : (finiteProduct x : ℂ) = ((∏ᶠ v, V v : ℝ) : ℂ) :=
    (map_finprod (Units.coeHom ℂ) (finiteModulus_support x)).trans
      ((finprod_congr (finiteModulus_apply x)).trans (map_finprod Complex.ofRealHom hV).symm)
  rw [hf, hv, NumberField.FinitePlace.prod_eq_inv_abs_norm (norm_ne_zero x)]
  norm_cast

theorem finiteProduct_mul (x y : (Extension d)ˣ) :
    finiteProduct (x * y) = finiteProduct x * finiteProduct y := by
  unfold finiteProduct
  rw [← finprod_mul_distrib (finiteModulus_support x) (finiteModulus_support y)]
  exact finprod_congr fun v => by simp only [finiteModulus, map_mul]

theorem finiteProduct_pow (x : (Extension d)ˣ) (n : ℕ) :
    finiteProduct (x ^ n) = finiteProduct x ^ n := by
  unfold finiteProduct
  rw [finprod_pow (finiteModulus_support x)]
  exact finprod_congr fun v => by simp only [finiteModulus, map_pow]

variable (T : Finset (FinitePlace K))

/-- A positive rational integer greater than one and congruent to one at every selected prime. -/
def scalarInteger : ℕ := (∏ v ∈ T, Ideal.absNorm v.asIdeal) + 1

theorem one_lt_scalarInteger : 1 < scalarInteger T := by
  have h : 0 < ∏ v ∈ T, Ideal.absNorm v.asIdeal :=
    Finset.prod_pos fun v _ => lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  exact Nat.succ_lt_succ h

theorem scalarInteger_notMem {v : FinitePlace K} (hv : v ∈ T) :
    (scalarInteger T : 𝓞 K) ∉ v.asIdeal := by
  let M := ∏ w ∈ T, Ideal.absNorm w.asIdeal
  have hM : (M : 𝓞 K) ∈ v.asIdeal := by
    unfold M
    rw [Nat.cast_prod]
    exact Ideal.prod_mem _ hv (Ideal.absNorm_mem _)
  intro h
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    simpa [scalarInteger, M] using v.asIdeal.sub_mem h hM
  exact v.isPrime.one_notMem h1

def scalarStep : Kˣ :=
  Units.mk0 (scalarInteger T : K) (Nat.cast_ne_zero.mpr (ne_of_gt
    (lt_trans Nat.zero_lt_one (one_lt_scalarInteger T))))

theorem scalarStep_norm (d : K) :
    Algebra.norm K (scalarUnits d (scalarStep T)).val = (scalarInteger T : K) ^ 2 := by
  rw [scalarUnits_val, Algebra.norm_algebraMap, QuadraticAlgebra.finrank_eq_two]
  rfl

theorem finiteModulus_scalarStep (d : K) {v : FinitePlace K} (hv : v ∈ T) :
    finiteModulus (scalarUnits d (scalarStep T)) v = 1 := by
  have hv1 : NumberField.FinitePlace.equivHeightOneSpectrum.symm v (scalarInteger T : K) = 1 := by
    rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
      ← map_natCast (algebraMap (𝓞 K) K), NumberField.FinitePlace.norm_eq_one_iff_notMem]
    exact scalarInteger_notMem T hv
  apply Units.ext
  rw [finiteModulus_apply, scalarStep_norm, map_pow, hv1, one_pow, Complex.ofReal_one, Units.val_one]

theorem finiteProduct_scalarStep (d : K) :
    (finiteProduct (scalarUnits d (scalarStep T)) : ℂ) =
      ((((scalarInteger T : ℝ) ^ Module.finrank ℚ K) ^ 2)⁻¹ : ℝ) := by
  rw [finiteProduct_norm, scalarStep_norm, map_pow, Algebra.norm_natCast,
    Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, abs_of_nonneg (sq_nonneg _)]

theorem finiteProduct_scalarStep_injective (d : K) :
    Function.Injective fun n : ℕ => finiteProduct (scalarUnits d (scalarStep T) ^ n) := by
  have h : (1 : ℝ) < (scalarInteger T : ℝ) := by exact_mod_cast one_lt_scalarInteger T
  have h' := one_lt_pow₀ h (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have h'' := one_lt_pow₀ h' (by decide : (2 : ℕ) ≠ 0)
  intro m n he
  have hc := congrArg (fun z : ℂˣ => (z : ℂ)) he
  simp only [finiteProduct_pow, Units.val_pow_eq_pow_val, finiteProduct_scalarStep,
    ← Complex.ofReal_pow, Complex.ofReal_inj, inv_pow, inv_inj] at hc
  exact pow_right_injective₀ (zero_lt_one.trans h'') h''.ne' hc

def scalarLift (x : (Extension d)ˣ) (n : ℕ) :=
  x * scalarUnits d (scalarStep T) ^ n

theorem scalarLift_hilbertMap (x : (Extension d)ˣ) (n : ℕ) :
    hilbertMap d (scalarLift T x n) = hilbertMap d x := by
  rw [scalarLift, map_mul, map_pow, hilbertMap_scalarUnits, one_pow, mul_one]

theorem scalarLift_finiteModulus (x : (Extension d)ˣ) (n : ℕ)
    {v : FinitePlace K} (hv : v ∈ T) :
    finiteModulus (scalarLift T x n) v = finiteModulus x v := by
  have h : finiteModulus (scalarLift T x n) v =
      finiteModulus x v * finiteModulus (scalarUnits d (scalarStep T)) v ^ n := by
    simp only [scalarLift, finiteModulus, map_mul, map_pow]
  rw [h, finiteModulus_scalarStep T d hv, one_pow, mul_one]

theorem scalarLift_truncatedProduct (x : (Extension d)ˣ) (n : ℕ) :
    truncatedProduct T (scalarLift T x n) = truncatedProduct T x :=
  Finset.prod_congr rfl fun _ hv => scalarLift_finiteModulus T x n hv

theorem scalarLift_omitted_injective (x : (Extension d)ˣ) :
    Function.Injective fun n => omittedProduct T (scalarLift T x n) := by
  intro m n h
  change omittedProduct T (scalarLift T x m) = omittedProduct T (scalarLift T x n) at h
  have he : finiteProduct (scalarLift T x m) = finiteProduct (scalarLift T x n) := by
    rw [← truncated_mul_omitted T, ← truncated_mul_omitted T, scalarLift_truncatedProduct,
      scalarLift_truncatedProduct, h]
  rw [scalarLift, scalarLift, finiteProduct_mul, finiteProduct_mul] at he
  exact finiteProduct_scalarStep_injective T d (mul_left_cancel he)

theorem exists_lift_outside (x : (Extension d)ˣ) :
    ∃ y : (Extension d)ˣ, hilbertMap d y = hilbertMap d x ∧
      (∀ v ∈ T, finiteModulus y v = finiteModulus x v) ∧
      truncatedProduct T y ≠ finiteProduct y := by
  have h : ∃ n, omittedProduct T (scalarLift T x n) ≠ 1 := by
    by_contra! hc
    exact Nat.zero_ne_one (scalarLift_omitted_injective T x ((hc 0).trans (hc 1).symm))
  obtain ⟨n, hn⟩ := h
  exact ⟨scalarLift T x n, scalarLift_hilbertMap T x n, fun _ hv => scalarLift_finiteModulus T x n hv,
    mt (truncated_eq_iff T _).mp hn⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
