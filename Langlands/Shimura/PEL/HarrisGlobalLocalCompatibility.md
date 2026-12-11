# Global and prime-local compatibility of actions of the Harris order

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum`.

Kottwitz's moduli problem (Kottwitz, J. Amer. Math. Soc. 5 (1992), §5) puts two
conditions on an action of the order on an abelian scheme with a homomorphism
to its dual: the action is compatible with the Rosati involution, and the Lie
algebra satisfies the determinant condition. The Library states these
conditions in two ways:

- over the \(T_0\)-integers \(\mathcal O_{K,T_0}\) of \(K\), for an action
  \(\alpha\) of the Harris order \(\mathfrak O\)
  (`D.harrisHodgePELIntegralOrder C`). This is `GlobalCompatibleAction` in
  `Langlands/Shimura/PEL/HarrisGlobalActionLocus.lean`. Its determinant
  condition uses the integral basis `D.harrisHodgePELIntegralBasis C` and a
  polynomial `f` over \(\mathcal O_{K,T_0}\) whose image in \(K\) is the
  reflex determinant of that basis (`D.integralBasisReflexDeterminant C`);
- over \(\mathcal O_K\otimes\mathbb Z_{(p)}\)
  (`PrimeLocalRingOfIntegers K p`), for an action of the integer order of a
  prime-local datum `Dat`. This is `CompatibleIntegerOrderAction` in
  `Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalActionLocus.lean`. It is
  stated through the localized action, the datum's basis and the datum's
  determinant polynomial.

This module shows that the two agree when \(p\) is not below \(T_0\) and the
prime-local datum is built from the integral basis of the Harris order and the
image of `f`.

Throughout, `Dat` is a prime-local datum whose order is the
\(\mathbb Z_{(p)}\)-span of the Harris order (`hOrder`). Also \(p\) is not
below \(T_0\) (`hp : p ∉ primesBelow K T₀`), and `f` is a polynomial over
\(\mathcal O_{K,T_0}\) whose image in \(K\) is the reflex determinant of the
integral basis (`hf`).

## Definitions

- `withIntegralBasis`: the datum `Dat.withBasis` with the same order and
  lattice as `Dat`. Its basis is `Dat.integralBasisOrderBasis hOrder`, the basis
  of the prime-local order coming from the integral basis of the Harris order.
  Its determinant polynomial is the image of `f` under `integerToPrimeLocal`
  (\(\mathcal O_{K,T_0}\to\mathcal O_K\otimes\mathbb Z_{(p)}\)). The required
  identity of determinant polynomials is `Dat.integralBasisDeterminant_map`.
- `integerOrderEquivHarris`: the \(\mathbb Z\)-algebra isomorphism between
  the integer order of `withIntegralBasis` and the Harris order. It is
  `Subalgebra.equivOfEq` for `integerOrder_withIntegralBasis`, so both
  directions are the identity on elements of the ambient algebra \(A\)
  (`coe_integerOrderEquivHarris`, `coe_integerOrderEquivHarris_symm`).

## Results

- `integerOrder_withIntegralBasis`: the integer order of `withIntegralBasis`
  is the Harris order. This is `Dat.integerOrder_withBasis_integralBasis`.
- `integerOrderEquivHarris_involution`: `integerOrderEquivHarris` carries the
  involution of the integer order (`integerOrderInvolution`) to the involution
  of the Harris order (`harrisHodgePELIntegralInvolution`). Both are
  restrictions of the involution of the Harris PEL algebra, so the two
  elements of \(A\) agree by definition (`Subtype.ext rfl`).
- `rescaledOrderDeterminant_one`: for any prime-local datum, the rescaled
  determinant polynomial `rescaledOrderDeterminant` with all units equal to
  \(1\) is the datum's determinant polynomial. Substituting \(1\cdot X_k\) for
  every variable is the identity (`MvPolynomial.eval₂_eta`).
- `compatibleIntegerOrderAction_withIntegralBasis_iff`: let `s` make a scheme
  \(S\) a scheme over \(\mathcal O_K\otimes\mathbb Z_{(p)}\). Let \(B\) be an
  abelian scheme over \(S\) with a dual witness \(W\), a homomorphism
  `lam` from \(B\) to its dual, and a ring homomorphism
  \(\alpha\colon\mathfrak O\to\operatorname{End}B\). Then the prime-local
  conditions of `withIntegralBasis` hold for the action \(\alpha\circ e\) of
  its integer order, where \(e\) is `integerOrderEquivHarris`, if and only if
  `GlobalCompatibleAction` holds for \(\alpha\). Here \(S\) is made a scheme
  over \(\mathcal O_{K,T_0}\) by composing `s` with
  \(\operatorname{Spec}\) of `integerToPrimeLocal`.

## Proof of the comparison

Unfold both conditions into their Rosati and determinant parts and compare the
parts separately.

Rosati part. By `rosatiCompatible_localizedIntegerOrderAction_iff`, the
prime-local Rosati condition for the localized action is equivalent to the
equations
\(\mathrm{lam}\circ\alpha(e(x^*))=\alpha(e(x))^\vee\circ\mathrm{lam}\) for all
\(x\) in the integer order. Here \(x^*\) is `integerOrderInvolution` and
\((\cdot)^\vee\) is the dual morphism `W.map P W`. By
`integerOrderEquivHarris_involution`, \(e(x^*)\) is the Harris involution of
\(e(x)\). Since \(e\) is bijective, these are the global equations for all
elements of \(\mathfrak O\). Use \(e^{-1}\) in one direction and \(e\) in the
other.

Determinant part. Apply `determinantCondition_iff_rescaledOrderDeterminant`
(`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalDeterminantComparison.lean`)
with:

- the action \(\alpha\) of \(\mathfrak O\);
- the integral basis of the Harris order as the family of order elements;
- all units equal to \(1\).

Its hypothesis asks that the \(p\)-localization of \(\alpha\) at each basis
vector \(b_k\) equal the localized action at the \(k\)-th basis vector of
`withIntegralBasis`. That basis vector is the image of \(e^{-1}(b_k)\) under
`integerOrderInclusion`, as both have underlying element \(b_k\) in \(A\)
(`coe_integralBasisOrderBasis`). So `localizedIntegerOrderAction_apply_inclusion`
and `endToEndP_apply` give the hypothesis. The lemma turns the prime-local
determinant condition into this: on every finite free chart of the Lie algebra
and every open \(V\) in it, the Lie determinant of \(\alpha\) at the integral
basis is the image of `rescaledOrderDeterminant 1` under global sections of
`s` followed by restriction to \(V\).

Unfolding `LieDeterminantCondition` gives the global condition in the same
form, with the image of `f` under global sections of the composite structure
morphism followed by restriction to \(V\). The two polynomials agree:

- `rescaledOrderDeterminant_one` replaces `rescaledOrderDeterminant 1` by the
  image of `f` under `integerToPrimeLocal`.
- `secHom_postcomp_specMap` writes global sections of the composite as
  `integerToPrimeLocal` followed by global sections of `s`.
- `MvPolynomial.map_map` combines the maps, and the remaining ring
  homomorphisms agree by definition.

Rewriting with this equality turns the prime-local condition into the global
one.
