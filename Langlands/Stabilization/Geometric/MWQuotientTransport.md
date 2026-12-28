# Quotient measures in the comparison of weighted unit integrals

`Langlands.Stabilization.MWQuotientTransportStatement` gives a criterion
for the transport data of a `WeightedOrbital.Row` in `MWWeightedTransport`.
It applies on the product over the finite places added to \(V\) in \(W\).

## The two Haar normalizations

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`), the direct weighted
integral uses Haar measures on the ambient group and the Levi centralizer.
For the group itself and trivial character its integrand at \(Hx\) is
\(f(x^{-1}\gamma x)v(x)\), with \(H=M_\gamma(F)\). The integral has the
additional factor \(D^G(\gamma)^{1/2}\). In II.4.1–2, pp. 300–303, the
ambient measure gives the hyperspecial subgroup mass one, and a change
of hyperspecial subgroup enters the comparison in II.4.2(3).

The same ambient convention occurs in vol. 2, VI.1.1, p. 592
(`moeglin-waldspurger-2016-twisted-stabilization-2`). Consider the
ordinary case of VI.5.5, p. 697, in the comparison of VI.5.2(1), p. 694.
In `Units` we allow any fixed Borel Haar measure \(dg_v\) on each
local group of rational points. The unit in those coordinates is
\(\mathbf 1_{K_v}/dg_v(K_v)\) for a compact open subgroup \(K_v\).
`Units.pointTopology` is the rational point topology. The topological
group and second countability properties follow from the affine
finite-type group over the finite completion.

For the product \(G\) of these groups write \(dg=\prod_v dg_v\),
\(K=\prod_v K_v\), and \(K'=\prod_v K'_v\). For a row with centralizing
subgroup \(H\) and measure \(d\dot x\) on \(H\backslash G\),
`Row.WeilNormalized` requires \(H\) closed, the quotient measurable
structure Borel and a two-sided Haar measure \(dh\) on \(H\) such that
\[
 dh(H\cap K)c=1,\qquad
 \int_{H\backslash G}\int_H \phi(hx)\,dh\,d\dot x
   =\int_G\phi(x)\,dg .
\]
Here \(c\) is an extended nonnegative real. The product equation forces a
finite positive mass and determines its reciprocal. The integration
condition is `QuotientIntegration.IsCompatible`, including a nonzero,
regular, right invariant quotient measure and integrable averages with
this formula for all continuous compactly supported complex functions.

## Comparison

Assume `AdjointInnerHaarStatement`. The product \(a\) of the specified
adjoint actions preserves \(dg\), independently of the unit subgroups.
Now suppose \(a_v K_v=K'_v\) and \(K'_v\) is open at each place.
Take two rows normalized as above for \(K,K'\), respectively, with
the same \(c\). Suppose
\[
 a^{-1}(H')=H,\qquad \gamma'=a(\gamma),\qquad D'=D,\qquad
 v'(H'a(x))=v(Hx)\quad(x\in G).
\]
Then `Row.Transport` exists. In particular the map
\(Hx\mapsto H'a(x)\) identifies the two specified quotient measures.
The separate normalizations and the common stabilizer mass suffice
without a prior comparison of the quotient measures.

This criterion is derived from Haar uniqueness and quotient integration.
It can be used separately for each term and parameter in
`IntegralFamily.data` for both the ambient and auxiliary groups. The
arithmetic identification of the rows, the normalization of the
centralizer measures, the geometric identities above and the evaluation
of the sums and limits remain hypotheses in such an application.
