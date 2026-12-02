# Hilbert reciprocity for the variable of `k(X)`

Let `k` be a finite field with `q` elements and `n ≥ 1` an integer such that `k(X)`
contains a primitive `n`-th root of unity. The module
`Langlands.KTheory.RatFuncHilbertProduct` proves, as
`finprod_curvePlaceHilbertSymbol_ratFuncX hζ c`, that for every unit `c` of `k(X)`

`∏ᶠ v, curvePlaceHilbertSymbol hζ v c (ratFuncXUnit k) = 1`,

the product over all places `v : AlgebraicCurve.Place k (RatFunc k)` of the local
arithmetic Hilbert symbols `(c, X)_v` with values in `μ_n(k(X))`, where
`ratFuncXUnit k` is `X` as a unit.

This is the case `g = X` of Weil's reciprocity law for the tame symbols of `k(X)`,
`∏_v N_{k(v)/k} (f, g)_v = 1`, in Bass and Tate, *The Milnor ring of a global field*,
Algebraic K-theory II (Springer LNM 342, 1973), §5, Theorem (5.6)′, printed p. 380,
raised to the power `(q - 1)/n`. Bass and Tate prove the general law on pp. 380–381 by
factoring two coprime polynomials over an algebraic closure. The proof here is a
direct computation for the second entry `X`: it evaluates every local symbol by the
tame formula and reduces the first entry to constants and monic irreducible
polynomials.

The tame formula used is `functionFieldHilbert_tame` from
`Langlands.KTheory.FunctionFieldHilbertTame`: the reduction of `(a, b)_v` to the residue field
`κ_v` is the inverse of the tame symbol `curvePlaceTameSymbol v a b` raised to the
power `(|κ_v| - 1)/n`, and the symbols `(a, b)_v` have finite support in `v`. The tame
symbol is the residue of Milnor's quotient `(-1)^(ij) a^j b^(-i)` with `i = ord_v a`
and `j = ord_v b`.

## Local evaluation on a function field

Here `F` is a function field over the finite field `k` with its given `RatFunc k`
structure.

- `curvePlaceHilbertSymbol_mul_left` states that the local symbols are
  multiplicative in the first entry, from `hilbertNormResidue_mul_left` of
  `Langlands.KTheory.HilbertNormResiduePairing`.
- `ord_algebraMap_units` proves that nonzero constants have order zero at every place.
- `curvePlaceTameSymbol_mul_residue_eq_one` proves that the tame symbol times the
  residue of an integral `y` is `1` whenever
  `(-1)^(ij) a^j b^(-i) y - 1` has valuation less than `1`;
  `curvePlaceTameSymbol_mul_algebraMap_eq_one` is the case of a constant `y`.
  `curvePlaceTameSymbol_eq_one_of_ord` proves that the tame symbol is `1` when both
  entries have order zero.
- `curvePlaceHilbertSymbol_eq_restrict` proves: if `y` in `κ_v` satisfies
  `tame_v(a, b) · y = 1` and the root of unity `z ∈ μ_n(k)` maps to
  `y ^ ((|κ_v| - 1)/n)` in `κ_v`, then `(a, b)_v` is the image of `z` under
  `restrictRootsOfUnity (algebraMap k F) n`. Both sides are compared after the
  injective maps from `μ_n(F)` to the roots of unity of the completion and then to its
  residue field, using the tame formula and
  `curvePlaceValuativeResidueEquiv_residue`.
- `curvePlaceHilbertSymbol_eq_one_of_ord` proves that `(a, b)_v = 1` when both
  entries have order zero at `v`.
- For `n ∣ q - 1`, `unitsPowRootsOfUnity hn : kˣ →* μ_n(k)` is `t ↦ t ^ ((q - 1)/n)`.
  `curvePlaceHilbertSymbol_eq_of_card` proves that at a place with `|κ_v| = q`,
  if `tame_v(a, b)` times the constant `t` is `1`, then `(a, b)_v` is the image of
  `t ^ ((q - 1)/n)`.

## The three relevant places of `k(X)`

The places of `k(X)` are described by `place_ratFunc_cases` and the order and residue
formulas of `Langlands.Global.RatFuncPlaceClassification`.

- `ratFuncZeroPlace k` is the place `RationalFunctionField.finitePlace k` of the
  irreducible `X`; `ord_ratFuncZeroPlace_X` and `ord_ratFuncInfinitePlace_X` give
  `ord X = 1` there and `ord X = -1` at the place at infinity, and
  `ord_ratFuncInfinitePlace_polynomial` gives `ord p = -deg p` at infinity.
- `ord_finitePlace_self` and `ord_finitePlace_eq_zero` give the order of a polynomial
  at the place of an irreducible `P`: `1` for `P` itself and `0` for polynomials not
  divisible by `P`. `notMem_of_ne_heightOneSpectrumOfIrreducible` and
  `ord_ofHeightOneSpectrum_X` give order zero of `P`, respectively of `X`, at the
  place of every other height-one prime of `k[X]`.
- `natCard_ratFuncZeroPlace_residueField` proves that the residue field at `X = 0`
  has `q` elements, and `dvd_card_sub_one_of_ratFunc` derives `n ∣ q - 1` there from
  the primitive `n`-th root of unity in the completion.
- `inftyValuation_div_lt_one` proves that `p/q` lies in the maximal ideal at infinity
  when `deg p < deg q`.
- `mulSupport_subset_zero_infinite` proves that `(a, X)_v` is `1` outside `X = 0` and
  infinity when `a` has order zero at every other finite place.

## The generators

- Constants, `finprod_ratFuncX_const`: for `u ∈ kˣ`, the tame symbol of `(u, X)` is
  `u` at `X = 0` and `u⁻¹` at infinity, so the two local symbols are the images of
  `(u⁻¹)^((q-1)/n)` and `u^((q-1)/n)`, and all other symbols are `1`.
- The variable, `finprod_ratFuncX_X`: the tame symbol of `(X, X)` is `-1` both at
  `X = 0` and at infinity, and `(-1)·(-1) = 1`.
- A monic irreducible `P ≠ X` of degree `d`, `finprod_ratFuncX_monic`. At the place
  of `P` the tame symbol is the inverse of the residue `x̄` of `X` in `κ_P ≅ k[X]/(P)`,
  a field with `q^d` elements (`natCard_finitePlace_residueField`). Over a finite
  field, `FiniteField.algebraMap_norm_eq_pow` writes the norm to `k` as
  `N(x̄) = x̄ ^ ((q^d - 1)/(q - 1))`, so
  `x̄ ^ ((q^d - 1)/n) = N(x̄) ^ ((q - 1)/n)` (`nat_div_mul_div`), and
  `norm_residue_X_finitePlace` proves `N(x̄) = (-1)^d P(0)` from
  `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly` for the power basis of
  `AdjoinRoot P`, whose generator has minimal polynomial `P`. This constant is
  `monicNormUnit`. At `X = 0` the tame symbol is the residue `P(0)` of `P`. At
  infinity Milnor's quotient is `(-1)^d X^d / P`, and its tame symbol is `(-1)^d`
  because `X^d / P - 1 = (X^d - P)/P` lies in the maximal ideal there, `P` being monic
  of degree `d`.
  The three local symbols are the images of the powers `(q - 1)/n` of
  `(-1)^d P(0)`, `P(0)⁻¹` and `((-1)^d)⁻¹`, whose product is `1`; at every other
  place both `P` and `X` have order zero.

## The product formula

`ratFuncXProduct hζ : (RatFunc k)ˣ →* μ_n(k(X))` is `c ↦ ∏ᶠ v, (c, X)_v`; it is a
homomorphism by first-entry multiplicativity and `finprod_mul_distrib`, using the
finite support from the tame formula. By the three cases it is trivial on constants
and on monic irreducible polynomials. Induction on the prime factorization
(`UniqueFactorizationMonoid.induction_on_prime`) makes it trivial on every nonzero
polynomial: a prime polynomial is a monic irreducible times its leading coefficient,
a constant. Writing `c = num c / denom c` gives
`finprod_curvePlaceHilbertSymbol_ratFuncX`.
