# Galois invariance of the weighted unit

Let $K/F$ be a finite extension of nonarchimedean local fields with compatible
valuations. Let $E$ identify the base changes of the ambient group $G$ and
its Levi with the upper groups, compatibly with the Levi inclusions. Assume a
`TorusAlignment`, local Lie families on a common flat, and an isomorphism
from the base changed integral model to the upper model inducing the
ambient identification $e_G$. Suppose that the upper Lie representative is
$\operatorname{Ad}(m)E_{\mathrm{Lie}}(y)$ for the lower representative $y$
and the image $m$ of an upper rational Levi element. For any
$\sigma\in\operatorname{Aut}_F(K)$ and $g\in G_K(K)$,
`TorusAlignment.weightedUnit_galois` gives the equality
$$
W'([m e_G(\sigma g)])=W'([m e_G(g)])
$$
for the weighted unit of the upper class. The automorphism acts on $g$
before the identification and translation. No invariance assumption on the
chosen upper representative is needed.

## The integral structures

`RationalLie.extend` extends the dual-number point of a rational Lie vector
to the canonical base change. `conjugate_smul` compares rational sections
with coefficient points via the pullback projection, then uses naturality of
the adjoint action and its compatibility with the base change equivalence.
`conjugate_extend` follows because applying an $F$-automorphism of $K$ to
the coefficients of an extended vector fixes them.

By `GaloisCohomology.Local.valuation_algEquiv_apply`, both valuation
inequalities comparing $x$ and $\sigma x$ hold, hence their normalized
orders are equal. `RationalLie.onIntegers` restricts $\sigma$ and its inverse
to the valuation ring using the nonnegative order criterion. Applying
`integralPointMap_coefficientConjugateSection` and
`lieMap_coefficientConjugateLie` to this restriction preserves the images of
integral sections and integral tangent vectors in the generic fibre. Thus
$\operatorname{Ad}(g)y_K$ integral implies $\operatorname{Ad}(\sigma g)y_K$
integral. Applying the same implication to $\sigma^{-1}$ gives the converse.

## Transport and the two factors

The isomorphism of models and its inverse transport both integral points and
Lie lattices. Naturality for the differential of $e_G$ therefore gives the
same equivalence of lattice tests in upper coordinates. For the weighted
unit, left multiplication by $m$ preserves the Arthur weight by
`weight_levi_mul`. The two remaining weights agree by `weight_conjugate`
using preservation of orders and integral points. In the indicator factor
$\operatorname{Ad}(m^{-1})$ cancels the translation of the representative,
and the transported lattice equivalence applied to $g^{-1}$ finishes the
proof.
