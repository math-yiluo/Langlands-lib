# Compact open tests for an ordered change of twists

AGIKMS §1.6 (pp. 21–22) fixes the matching of test functions. In the
application of Hypothesis 5.1.1 to Theorem 5.4.1 (pp. 97, 102–103), the
ordered comparison at the swapped tempered key must use the indicated
component of the classical group and the indicated order of the two factors.
This module gives an internal reduction of the geometric inputs of
`LocalAubertTwistProjection` to characteristic functions.

## Support and products

`Orbital.indicators U` consists of characteristic functions of compact
clopen subsets of \(U\). For a Schwartz–Bruhat function \(f\) supported in
\(U\), `span_indicators` uses the finite range of a compactly supported
locally constant function. For each nonzero value \(z\), the fiber \(f^{-1}(z)\)
is compact, clopen and contained in \(U\). Summing its indicator weighted
by \(z\) over these values gives \(f\), including when \(f=0\).

Taking \(U\) to be the whole space gives `span_all_indicators`.
`distributions_on_rectangles` applies span induction once in each variable.
If a distribution on \(X\times Y\) evaluates a tensor of two indicators as
the product of the respective distributions, the same holds on every
pure tensor. The proof uses bilinearity of the external tensor.

## Application to the normalized equations

For an ordered chart and a linear form \(\pi\) on its vector of regular
row values, `Ordered.sourceEvaluation` evaluates \(\pi\) on the transferred
source rows after pulling the test back along \(z\mapsto\mathrm{point}(z)
\,\mathrm{rep}\). `Ordered.productEvaluation` evaluates \(\pi\) on the
stable orbital integrals of a test pulled back from the connected product.
Linearity follows from that of the respective orbital forms and of \(\pi\).

`Side.TwistRows.StableValues.onIndicators` constructs the generating
family from compatible stable classes for compact open indicators on the
connected subgroup at a key. The principal ratio equations and the ordered
readings must hold for the same class. The local projection hypothesis
is retained. `Generators.factorDistribution` transports each ordered
distribution along the equality identifying the factor group with the
group at its key. Its value on the restriction of an extended connected
test is precisely `Generators.value`.

`Orbital.Atlas.TwistProjection.ofIndicators` uses the same linear form on
both sides for each reference row. The source comparison is required only
on indicators supported where \(z\,\mathrm{rep}^{-1}\) lies in the identity
subgroup. `Charts.support_iff` uses `TrivialEndpoint` to identify this
condition with the required support, including the orthogonal endpoint.
Equality extends over the span by linearity. The target comparison is
required on rectangles of compact open sets of the two connected factors.
The product lemma and the factor transport give the comparison for all
ordered pairs of connected tests. Thus these checks supply a
`TwistProjection`, which can be used directly in `LocalAubertProjectedRows`.
Construction of the chart, the stable classes on generators, and verification
of the geometric comparisons on indicators remain explicit inputs.
