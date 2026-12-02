# The places of the rational function field

The module `Langlands.Global.RatFuncPlaceClassification` describes the places
`AlgebraicCurve.Place k (RatFunc k)` of the rational function field `k(X)` over a field
`k`. It is the classical description in Bass and Tate, *The Milnor ring of a global
field*, Algebraic K-theory II (Springer LNM 342, 1973), §5, printed p. 375: the degree
valuation `v_∞(f) = -deg f` is a discrete valuation of `k(X)` trivial on `k`, with local
parameter `1/X`, and every other one comes from a unique monic irreducible polynomial
`π_v ∈ k[X]`, which is a local parameter, with residue field `k[X]/(π_v)`. The Lean
classification rests on Mathlib's Ostrowski theorem for `RatFunc`, in
`Mathlib.NumberTheory.RatFunc.Ostrowski`.

## Places of height-one primes

For a Dedekind domain `R` with fraction field `F`, a field `K` and compatible algebra
structures, and a height-one prime `w` of `R`, `Place.ofHeightOneSpectrum w` is the
place whose valuation subring is that of the adic valuation of `w`, defined in
`Langlands.AnthropicFLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup`.

- `place_adicValuation_surjective` proves that the normalized valuation
  `v.adicValuation` of every place `v` is onto `ℤᵐ⁰`.
- `adicValuation_ofHeightOneSpectrum` proves that the normalized valuation of
  `Place.ofHeightOneSpectrum w` is the adic valuation `w.valuation F`. The two
  valuations are equivalent and both onto `ℤᵐ⁰`, and
  `AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective` turns this into
  equality.
- `ord_ofHeightOneSpectrum_generator` proves that a generator `π ≠ 0` of `w` has
  order `1` at the place, and `ord_ofHeightOneSpectrum_eq_zero` proves that an element
  of `R` outside `w` has order `0`.

## The place at infinity

- `ratFuncInfinitePlace k` is the place whose valuation subring is that of
  Mathlib's degree valuation `RatFunc.inftyValuation k`, `f ↦ exp (deg f)` in
  multiplicative notation. Constants have valuation at most `1`; the valuation is
  nontrivial, so its valuation subring is not all of `k(X)`, and Mathlib's
  `Valuation.valuationSubring_isPrincipalIdealRing` makes the valuation subring a
  principal ideal ring, since the value group is nontrivial and cyclic.
- `inftyValuation_surjective` proves that the degree valuation is onto `ℤᵐ⁰`, using
  the powers of `X`.
- `adicValuation_ratFuncInfinitePlace` proves that the normalized valuation of the
  place at infinity is `RatFunc.inftyValuation k`, and `ord_ratFuncInfinitePlace`
  that the order of `f ≠ 0` at infinity is `-f.intDegree`.
- `X_notMem_ratFuncInfinitePlace` and `X_mem_ofHeightOneSpectrum` separate the two
  kinds of places: `X` is integral at every place of a height-one prime of `k[X]`
  and not at infinity. `ofHeightOneSpectrum_ne_ratFuncInfinitePlace` follows.

## Classification

- `exists_eq_ofHeightOneSpectrum` proves that a place `v` at which `X` is integral is
  `Place.ofHeightOneSpectrum w` for some height-one prime `w` of `k[X]`. Mathlib's
  `RatFunc.valuation_isEquiv_adic_of_valuation_X_le_one` gives a `w` whose adic
  valuation is equivalent to `v.adicValuation`; equivalent valuations have the same
  valuation subring, and places are determined by their valuation subrings.
- `eq_ratFuncInfinitePlace` proves that a place at which `X` is not integral is the
  place at infinity, by `RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X`.
- `place_ratFunc_cases` combines the two: every place of `k(X)` is the place of a
  height-one prime of `k[X]` or the place at infinity.

## Residue fields

- `exists_inftyValuation_sub_C_lt_one` proves that every `x` with degree valuation at
  most `1` differs from a constant `c` by an element of degree valuation less than
  `1`. Writing `x = p/q` with `q` monic and `deg p ≤ deg q`, the quotient `p /ₘ q` is
  a constant `c`, and `x - c = (p %ₘ q)/q` has negative degree.
- `algebraMap_ratFuncInfinitePlace_residueField_bijective` proves that `k` maps
  bijectively onto the residue field at infinity, and
  `natCard_ratFuncInfinitePlace_residueField` that the two have the same cardinality.
- `finite_finitePlace_residueField` proves that the residue field at the place
  `RationalFunctionField.finitePlace k hP` of an irreducible `P` is a finite
  `k`-module, through the isomorphism
  `RationalFunctionField.residueFieldEquivOfHeightOneSpectrum` with `k[X]/(P)` and the
  power basis of `AdjoinRoot P`.
- `natCard_finitePlace_residueField` proves, for finite `k`, that this residue field
  has `|k| ^ deg P` elements, from the degree formula
  `RationalFunctionField.deg_finitePlace`.
