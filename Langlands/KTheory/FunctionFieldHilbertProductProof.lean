import Langlands.KTheory.FunctionFieldHilbertProductStatement
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.KTheory.RatFuncHilbertProduct
import Langlands.Global.FunctionFieldSeparatingParameter

/-!
# Hilbert reciprocity over a global function field

Let `F` be a function field over a finite field `k` containing a primitive `n`-th root of
unity `ζ`. For units `a, b` of `F`, almost all local Hilbert symbols `(a, b)_v` are one and
their product over all places of `F` is one.

The proof reduces to the rational case. If `db ≠ 0` in `Ω[F⁄k]`, let `K = k(ζ) ⊆ F`, a
finite field. The element `b` is transcendental over `K`, so `X ↦ b` makes `F` an
extension of the rational function field `K(X)`; it is finite and separable because the
differentials `Ω[F⁄K(X)]` vanish. The places of `F` trivial on `k` are the places trivial
on `K`, with the same local symbols, and the norm compatibility of the local symbols
reduces `∏_v (a, b)_v` to `∏_w (N a, X)_w` over the places of `K(X)`, which is one. If
`db = 0`, choose `x` with `dx ≠ 0`; then `d(xb) ≠ 0`, and
`(a, b)_v = (a, xb)_v (a, x)_v⁻¹`.
-/

noncomputable section

universe u

open Polynomial KaehlerDifferential Langlands.Global

namespace Langlands.KTheory

section Places

variable {F : Type u} [Field F]

/-- A valuation subring contains the image of every finite field, whose nonzero elements are
roots of unity. -/
theorem algebraMap_mem_valuationSubring_of_finite {K : Type*} [Field K] [Finite K]
    [Algebra K F] (A : ValuationSubring F) (c : K) : algebraMap K F c ∈ A := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
    exact A.zero_mem
  have hpow : (algebraMap K F c) ^ Nat.card Kˣ = 1 := by
    have h : Units.mk0 c hc ^ Nat.card Kˣ = 1 := pow_card_eq_one'
    have h' := congrArg (fun u : Kˣ => algebraMap K F (u : K)) h
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, Units.val_one,
      map_one] at h'
    exact h'
  have hn : Nat.card Kˣ ≠ 0 := Nat.card_pos.ne'
  rw [← A.valuation_le_one_iff, ← pow_le_one_iff hn, ← map_pow, hpow, map_one]

/-- Over two finite fields of constants, the places of `F` are the same: each is a discrete
valuation subring of `F` other than `F`, and it contains the images of both fields. -/
def placeEquivOfFinite (k K : Type*) [Field k] [Finite k] [Algebra k F] [Field K]
    [Finite K] [Algebra K F] : AlgebraicCurve.Place k F ≃ AlgebraicCurve.Place K F where
  toFun v := ⟨v.toValuationSubring, algebraMap_mem_valuationSubring_of_finite _,
    v.ne_top', v.isPrincipalIdealRing'⟩
  invFun v := ⟨v.toValuationSubring, algebraMap_mem_valuationSubring_of_finite _,
    v.ne_top', v.isPrincipalIdealRing'⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem placeEquivOfFinite_toValuationSubring (k K : Type*) [Field k] [Finite k]
    [Algebra k F] [Field K] [Finite K] [Algebra K F] (v : AlgebraicCurve.Place k F) :
    (placeEquivOfFinite k K v).toValuationSubring = v.toValuationSubring :=
  rfl

end Places

section Symbols

variable {k K F : Type u} [Field k] [Finite k] [Field K] [Finite K] [Field F]
  [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
  {n : ℕ} [NeZero n]

/-- The local symbols do not depend on the field of constants used to describe the place. -/
theorem curvePlaceHilbertSymbol_placeEquivOfFinite (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) :
    curvePlaceHilbertSymbol hζ (placeEquivOfFinite k K v) a b =
      curvePlaceHilbertSymbol hζ v a b :=
  rfl

/-- The product of the local symbols does not depend on the field of constants. -/
theorem finprod_curvePlaceHilbertSymbol_placeEquivOfFinite
    (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    ∏ᶠ w : AlgebraicCurve.Place K F, curvePlaceHilbertSymbol hζ w a b =
      ∏ᶠ v : AlgebraicCurve.Place k F, curvePlaceHilbertSymbol hζ v a b := by
  rw [← finprod_comp_equiv (placeEquivOfFinite k K)]
  exact finprod_congr fun v => curvePlaceHilbertSymbol_placeEquivOfFinite hζ v a b

end Symbols

section Transfer

variable {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {n : ℕ} [NeZero n]

/-- The local symbol is multiplicative in its second entry. -/
theorem curvePlaceHilbertSymbol_mul_right (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b b' : Fˣ) :
    curvePlaceHilbertSymbol hζ v a (b * b') =
      curvePlaceHilbertSymbol hζ v a b * curvePlaceHilbertSymbol hζ v a b' := by
  dsimp only [curvePlaceHilbertSymbol]
  rw [map_mul (Units.map _) b b', ← hilbertNormResiduePairing_apply, map_mul, map_mul]
  rfl

/-- Hilbert reciprocity when the second entry has a nonzero differential: then `F` is a
finite separable extension of `K(b)` for `K = k(ζ)`, and the product reduces to the
rational case. -/
theorem finprod_curvePlaceHilbertSymbol_eq_one_of_kaehlerD_ne_zero
    (B : Module.Basis (Fin 1) F Ω[F⁄k]) (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ)
    (hb : D k F (b : F) ≠ 0) :
    ∏ᶠ v : AlgebraicCurve.Place k F, curvePlaceHilbertSymbol hζ v a b = 1 := by
  obtain ⟨ζ, hζmem⟩ := id hζ
  have hprim : IsPrimitiveRoot ζ n := (mem_primitiveRoots (NeZero.pos n)).mp hζmem
  have hint : IsIntegral k ζ :=
    IsIntegral.of_pow (NeZero.pos n) (by rw [hprim.pow_eq_one]; exact isIntegral_one)
  let K : IntermediateField k F := IntermediateField.adjoin k {ζ}
  have : FiniteDimensional k K := IntermediateField.adjoin.finiteDimensional hint
  have : Finite K := Module.finite_of_finite k
  have htr : Transcendental K (b : F) := fun halg =>
    transcendental_of_kaehlerD_ne_zero hb (halg.restrictScalars k)
  have hinj : Function.Injective (aeval (b : F) : K[X] →ₐ[K] F) :=
    transcendental_iff_injective.mp htr
  let ψ : RatFunc K →ₐ[K] F := RatFunc.liftAlgHom (aeval (b : F))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  let : Algebra (RatFunc K) F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  have : IsScalarTower k (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k K (RatFunc K), IsScalarTower.algebraMap_apply k K F]
    exact (ψ.commutes _).symm
  have hX : algebraMap (RatFunc K) F RatFunc.X = (b : F) := by
    change ψ RatFunc.X = _
    rw [← RatFunc.algebraMap_X, ← div_one (algebraMap K[X] (RatFunc K) Polynomial.X),
      ← map_one (algebraMap K[X] (RatFunc K)), RatFunc.liftAlgHom_apply_div]
    simp
  have hspan : ∀ ω : Ω[F⁄k], ∃ c : F,
      ω = c • D k F (algebraMap (RatFunc K) F RatFunc.X) := by
    rw [hX]
    exact exists_eq_smul_kaehlerD B hb
  have : Algebra.EssFiniteType k F := essFiniteType_functionField k F
  have : FunctionField K F := finite_of_forall_eq_smul (k := k) hspan
  have : Algebra.IsSeparable (RatFunc K) F := isSeparable_of_forall_eq_smul (k := k) hspan
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self k ζ⟩
  have hprimK : IsPrimitiveRoot ζK n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap K F) hprim
      (algebraMap K F).injective
  have hζK : (primitiveRoots n (RatFunc K)).Nonempty :=
    ⟨algebraMap K (RatFunc K) ζK, (mem_primitiveRoots (NeZero.pos n)).mpr
      (hprimK.map_of_injective (algebraMap K (RatFunc K)).injective)⟩
  have hbX : Units.map (algebraMap (RatFunc K) F : RatFunc K →* F) (ratFuncXUnit K) = b :=
    Units.ext hX
  have hcore := finprod_curvePlaceHilbertSymbol_ratFunc (k := K) hζK hζ a
    (by rw [hbX]; exact (functionFieldHilbert_tame hζ a b).2)
    (functionFieldHilbert_tame hζK _ _).2
  rw [finprod_curvePlaceHilbertSymbol_ratFuncX hζK, map_one, hbX] at hcore
  rw [← finprod_curvePlaceHilbertSymbol_placeEquivOfFinite (K := K) hζ a b]
  exact hcore

end Transfer

/-- Hilbert reciprocity over a global function field: almost all local Hilbert symbols of
two units are one, and their product over all places is one. -/
theorem functionFieldHilbertProduct : FunctionFieldHilbertProductStatement.{u} := by
  intro k F _ _ _ _ _ _ _ n _ hζ a b
  refine ⟨(functionFieldHilbert_tame hζ a b).2, ?_⟩
  obtain ⟨x, B, hB⟩ := exists_basis_kaehlerD k F
  have hx : D k F x ≠ 0 := hB ▸ B.ne_zero 0
  by_cases hb : D k F (b : F) = 0
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (map_zero _)
    let xU : Fˣ := Units.mk0 x hx0
    have hxb : D k F ((xU * b : Fˣ) : F) ≠ 0 := by
      rw [Units.val_mul, Units.val_mk0]
      exact kaehlerD_mul_ne_zero hx b.ne_zero hb
    have h1 := finprod_curvePlaceHilbertSymbol_eq_one_of_kaehlerD_ne_zero B hζ a (xU * b) hxb
    have h2 := finprod_curvePlaceHilbertSymbol_eq_one_of_kaehlerD_ne_zero B hζ a xU
      (by rwa [Units.val_mk0])
    simp_rw [curvePlaceHilbertSymbol_mul_right] at h1
    rw [finprod_mul_distrib (functionFieldHilbert_tame hζ a xU).2
      (functionFieldHilbert_tame hζ a b).2, h2, one_mul] at h1
    exact h1
  · exact finprod_curvePlaceHilbertSymbol_eq_one_of_kaehlerD_ne_zero B hζ a b hb

end Langlands.KTheory
