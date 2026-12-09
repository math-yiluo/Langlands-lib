# The determinant polynomial of the integral Harris order over \(S\)-integers

A PEL moduli problem over a ring of \(S\)-integers states Kottwitz's
determinant condition with a basis of a fixed global order and a
polynomial with \(S\)-integral coefficients.
[R. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §5, pp. 389–390](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
This module supplies both for the integral Harris order
`CentralSimpleUnitaryData.harrisHodgePELIntegralOrder` with its
\(\mathbb Z\)-basis `harrisHodgePELIntegralBasis`. It then shows that at a
prime \(p\) not below the finite set of places, the determinant
condition of a prime-local datum whose order is the
\(\mathbb Z_{(p)}\)-span of the integral order is the condition for this
basis and polynomial.

## Integral coefficients

- `exists_finset_integer_map_eq σ g`: every polynomial \(g\) over a
  number field \(K\) is the image of a polynomial over the \(T\)-integers
  `(T : Set (Global.FinitePlace K)).integer K` for some finite set
  \(T\) of finite places. Each nonzero coefficient \(c\) has negative
  valuation at only finitely many places (`HeightOneSpectrum.Support.finite`).
  \(T\) is the union of these finite sets over the coefficients of \(g\),
  and `MvPolynomial.mem_range_map_iff_coeffs_subset` gives the
  preimage.
- `IntegralBasisIndex D C` is `Fin (finrank ℤ (harrisHodgePELIntegralOrder C))`,
  the index type of the basis `harrisHodgePELIntegralBasis`.
- `integralBasisReflexDeterminant D C` is Kottwitz's reflex determinant
  polynomial of the integral basis, as vectors of \(A\), with
  coefficients transported to \(K\) by `harrisReflexToCM`. It is
  `kottwitzReflexDeterminantBaseChange` applied to that family.
- `exists_integer_integralBasisReflexDeterminant`: this polynomial has
  coefficients in the \(T\)-integers of \(K\) for some finite \(T\). It is
  `exists_finset_integer_map_eq` applied to it.
- `linearIndependent_rat_integralBasis`: the integral basis is linearly
  independent over \(\mathbb Q\) in \(A\). Its image in \(A\) is
  \(\mathbb Z\)-linearly independent, since the inclusion of the order is
  injective; `LinearIndependent.iff_fractionRing` passes to
  \(\mathbb Q\).

## The integral basis at a prime

Let `Dat` be a `HarrisKottwitzPrimeLocalDatum D C p` and assume
`hOrder : Dat.order.toSubmodule = span ℤ_(p) (harrisHodgePELIntegralOrder C)`.

- `integralBasis_mem`: each basis vector lies in `Dat.order`.
- `integralBasisFamily`: the basis as a family of `Dat.order`.
- `linearIndependent_integralBasisFamily`: the family is linearly
  independent over \(\mathbb Z_{(p)}\). A vanishing
  \(\mathbb Z_{(p)}\)-combination maps to a vanishing
  \(\mathbb Q\)-combination in \(A\). By
  `linearIndependent_rat_integralBasis` every coefficient has image zero
  in \(\mathbb Q\), and the map \(\mathbb Z_{(p)}\to\mathbb Q\) is injective
  (`PrimeLocalIntegers.toRat_injective`).
- `span_integralBasisFamily`: the family spans `Dat.order`. Every vector
  of the integral order is an integer combination of the basis
  (`Basis.sum_repr`). So the \(\mathbb Z_{(p)}\)-span of the integral order,
  which is `Dat.order` by `hOrder`, lies in the image of the span of the
  family.
- `integralBasisOrderBasis`: the resulting \(\mathbb Z_{(p)}\)-basis of
  `Dat.order` (`Module.Basis.mk`), with
  `coe_integralBasisOrderBasis` identifying its vectors in \(A\) with
  the integral basis.

## The determinant condition

`determinantCondition_iff_integralBasis hp f hf s B i`: let \(f\) be a
polynomial over the \(T\)-integers of \(K\) whose image in \(K\) is
`integralBasisReflexDeterminant D C`, and let \(p\) be a prime with
`hp : p ∉ primesBelow K T`. Then for every abelian scheme \(B\) over a
scheme over \(\mathcal O_K\otimes\mathbb Z_{(p)}\) with an action \(i\) of
`Dat.order`,

`Dat.DeterminantCondition s B i ↔ DeterminantConditionWith Dat s B i (integralBasisOrderBasis ·) (map (integerToPrimeLocal K T p hp) f)`.

The proof applies `determinantCondition_iff_of_basis` to the basis
`integralBasisOrderBasis`. Its hypothesis asks that the image of the
polynomial in \(K\) is the reflex determinant of that basis. The
composite of `integerToPrimeLocal K T p hp` with
`primeLocalRingOfIntegersToField K p` is the inclusion of the
\(T\)-integers (`primeLocalRingOfIntegersToField_integerToPrimeLocal`).
So the image is the image of \(f\), which is
`integralBasisReflexDeterminant D C` by `hf`, and
`coe_integralBasisOrderBasis` identifies the two families of vectors.
