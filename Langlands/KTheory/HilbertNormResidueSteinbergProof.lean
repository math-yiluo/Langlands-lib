import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.KTheory.HilbertNormResidueSteinbergStatement
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# Proof of the Steinberg identity for the arithmetic Hilbert symbol

This file proves `Langlands.KTheory.HilbertNormResidueSteinbergStatement`: for a
nonarchimedean local field `F` containing a primitive `n`-th root of unity and
units `a b : Fˣ` with `a + b = 1`, the arithmetic Hilbert norm-residue symbol
`hilbertNormResidue hζ a b` is `1`.

The argument is the one of Milnor, *Introduction to Algebraic K-Theory* (1971),
Remark 15.10 and Corollary 15.11, printed p. 152: `1 - b` is a norm from the
splitting field `E = radicalField F n b` of `X ^ n - b`, and the symbol `(a, b)`
is trivial when `a` is such a norm
(`hilbertNormResidue_eq_one_iff_mem_normSubgroup`). The norm statement
`one_sub_mem_range_norm_radicalField` holds over every field containing a
primitive `n`-th root of unity. Factor `X ^ n - b` into monic irreducible
factors `f`. Each `f` has a root `β` in `E`, and `β` generates `E` because every
other root of `X ^ n - b` is `β` times a root of unity of `F`. So `f` is the
characteristic polynomial of multiplication by `β`, and `f(1)` is the norm of
`1 - β`. Evaluating the factorization at `1` writes `1 - b` as a product of
norms.
-/

noncomputable section

namespace Langlands.KTheory

open Polynomial UniqueFactorizationMonoid Langlands.ClassFieldTheory.Local.KummerNorm

universe u v

/-- In a splitting field of `X ^ n - b` over a field with a primitive `n`-th
root of unity, any single root of `X ^ n - b` generates the whole field. -/
private theorem adjoin_root_eq_top {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n] {b : Fˣ} {β : E}
    [IsSplittingField F E (X ^ n - C (b : F))]
    (hζ : (primitiveRoots n F).Nonempty) (hβ : β ^ n = algebraMap F E (b : F)) :
    Algebra.adjoin F ({β} : Set E) = ⊤ := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hprim := ((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective
    (algebraMap F E).injective
  have hβ_ne : β ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hβ
    exact ((_root_.map_ne_zero (algebraMap F E)).mpr b.ne_zero) hβ.symm
  rw [eq_top_iff, ← IsSplittingField.adjoin_rootSet E (X ^ n - C (b : F)),
    Algebra.adjoin_le_iff]
  intro γ hγ
  have hγ_pow : γ ^ n = algebraMap F E (b : F) := by
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using
      (mem_rootSet_of_ne (X_pow_sub_C_ne_zero (NeZero.pos n) (b : F))).mp hγ
  obtain ⟨i, _, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := γ / β) (by
    rw [div_pow, hγ_pow, ← hβ, div_self (pow_ne_zero n hβ_ne)])
  have hγ_eq : γ = (algebraMap F E ζ) ^ i * β := by
    rw [hi, div_mul_cancel₀ _ hβ_ne]
  rw [hγ_eq]
  exact mul_mem (pow_mem ((Algebra.adjoin F ({β} : Set E)).algebraMap_mem ζ) i)
    (Algebra.subset_adjoin (Set.mem_singleton β))

/-- The value at `1` of the minimal polynomial of a power-basis generator is the
norm of `1 - gen`. -/
private theorem eval_one_minpoly_eq_norm {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] (pb : PowerBasis F E) :
    (minpoly F pb.gen).eval 1 = Algebra.norm F (1 - pb.gen) := by
  rw [← charpoly_leftMulMatrix pb, Matrix.eval_charpoly, Algebra.norm_eq_matrix_det pb.basis]
  simp only [map_sub, map_one]

/-- Over a field containing a primitive `n`-th root of unity, `1 - b` is a norm
from the splitting field `radicalField F n b` of `X ^ n - b`, for every unit `b`.
It is the product of the norms of `1 - β`, one root `β` for each monic
irreducible factor of `X ^ n - b`. -/
theorem one_sub_mem_range_norm_radicalField {F : Type u} [Field F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (b : Fˣ) :
    1 - (b : F) ∈ MonoidHom.mrange (Algebra.norm F : radicalField F n (b : F) →* F) := by
  classical
  let E := radicalField F n (b : F)
  let p : F[X] := X ^ n - C (b : F)
  have hp : p.Monic := monic_X_pow_sub_C _ (NeZero.ne n)
  have hsplits : (p.map (algebraMap F E)).Splits := IsSplittingField.splits E p
  have hprod : (normalizedFactors p).prod = p := by
    simpa [hp.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors p
  have heval : ((normalizedFactors p).map (evalRingHom 1)).prod = 1 - (b : F) := by
    rw [← map_multiset_prod (evalRingHom 1), hprod]
    simp [p, evalRingHom]
  rw [← heval]
  refine multiset_prod_mem _ fun x hx ↦ ?_
  obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hirr, hmonic, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hp.ne_zero).mp hf
  have hfsplits := hsplits.of_dvd (Polynomial.map_ne_zero hp.ne_zero) (Polynomial.map_dvd _ hdvd)
  obtain ⟨β, hroot⟩ := hfsplits.exists_eval_eq_zero (by
    rw [degree_map]
    exact (degree_pos_of_irreducible hirr).ne')
  have hroot' : aeval β f = 0 := by
    simpa only [aeval_def, eval₂_eq_eval_map] using hroot
  have hβ : β ^ n = algebraMap F E (b : F) := by
    obtain ⟨g, hg⟩ := hdvd
    have hpb : aeval β p = 0 := by rw [hg, map_mul, hroot', zero_mul]
    simpa only [p, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using hpb
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F β) (adjoin_root_eq_top hζ hβ)
  have hgen : pb.gen = β := PowerBasis.ofAdjoinEqTop_gen _ _
  refine ⟨1 - β, ?_⟩
  change Algebra.norm F (1 - β) = f.eval 1
  rw [minpoly.eq_of_irreducible_of_monic hirr hroot' hmonic, ← hgen]
  exact (eval_one_minpoly_eq_norm pb).symm

/-- The Steinberg identity for the arithmetic Hilbert norm-residue symbol: if
`a + b = 1` then `(a, b) = 1`, because `a = 1 - b` is a norm from the splitting
field of `X ^ n - b`. -/
theorem hilbertNormResidue_steinberg : HilbertNormResidueSteinbergStatement.{u} := by
  intro F _ _ _ _ n _ hζ a b hab
  let E := radicalField F n (b : F)
  have heq : (a : F) = 1 - (b : F) := eq_sub_iff_add_eq.mpr hab
  obtain ⟨x, hx⟩ := one_sub_mem_range_norm_radicalField hζ b
  change Algebra.norm F (x : E) = 1 - (b : F) at hx
  rw [← heq] at hx
  have hx_ne : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hx
    exact a.ne_zero hx.symm
  apply (hilbertNormResidue_eq_one_iff_mem_normSubgroup hζ a b).mpr
  exact ⟨Units.mk0 x hx_ne, Units.ext hx⟩

end Langlands.KTheory
