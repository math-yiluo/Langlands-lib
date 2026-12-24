# Comparing the adic generic stalk with the perverse fibre

The argument with the generic representation in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, proof of Proposition 7.7.4, uses
the stalk of a local system on the open of a support. Here the adic
monodromy functor and the ordinary stalk functor for the perverse heart
use different models. This module constructs their comparison.

For a map $t:\operatorname{Spec}\Omega\to U$ with $\Omega$ algebraically
closed, `adicFieldEquiv` identifies vectors in the adic stalk with
[values of condensed sections](FieldSections.md). Both are additive
bijections from maps out of the adic unit after pullback. Postcomposing
such maps with a scalar multiplies both values by that scalar, giving a
linear equivalence. `adicFieldEquiv_apply` specifies its value on every
section. `adicFieldEquiv_galois` identifies pullback by a field
endomorphism over $U$ with pullback of the corresponding condensed
section. Postcomposition by a morphism of adic sheaves gives naturality,
assembled in `adicFieldIso`.

At the chosen geometric point over $b\in U$, `adicFiberIso` applies this
comparison to the adic sheaf of a condensed module. The counit of the
coefficient equivalence on $U$ identifies the result with evaluation of
the original module.

For a perverse object $K$ with lisse ordinary cohomology and an index
$d\in\mathbb N$, `genericStalkEquiv` applies this last isomorphism to
$H^{-d} K$. Naturality gives `genericStalkComparison`, the
[endomorphism condition](GenericIntertwiners.md) for every $b$. The
comparison itself requires neither a dimension hypothesis nor genericity
of $b$. Using the degree to recover the whole object and proving that a
group action covers monodromy are separate steps.
