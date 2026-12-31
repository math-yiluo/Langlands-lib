# Arithmetic support of factored stable distributions

`StableSupport` asks for vanishing of the stable component of a simple
stage on symmetric tests at the radius and transferred class of each
absent parameter. Here an absent parameter has neither an admissible
presentation nor a proper decomposition. The component groups the
coefficients over the full fibre of the transfer on classes.

`LowerStable` requires this support for a strictly smaller group, with a
lower source having the same cuspidal type function and involution as the
upper source. On every fixed cuspidal class the lower relabelling must
carry the lower embedding to the upper embedding.

`StableFactors` uses the tensor decomposition of `HeckeParameter.Factors`
for an ambient component at radius $t$. For each pair of factors which
are both nonzero on symmetric tests, it requires two lower targets with
`LowerStable` and the parity and determinant conditions of `ProductTests`.
The degree and label equalities and the summation formula refer to the
very same factors.

`StableFactorsStatement` assumes `ProductRangeStatement`,
`BlockCancellationStatement`, support and exhaustion in strictly smaller
degrees, separation and rigidity. Under `StableFactors` one recovers
`HeckeParameter.Factors`. For a symmetric test, a nonzero component over
the class of $\psi$ forces $t$ to equal its radius and $\psi$ to be
admissible or proper. Two positive-degree self-dual sums then satisfy
`ProductBlocks` and add to the underlying multiset of $\psi$. In
particular, an absent parameter or a different radius gives a zero
component. Individual coefficients in that fibre may cancel.

This is an internal support argument for Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8). It leaves the construction of the factorizations and
the support of the principal stable term separate.
