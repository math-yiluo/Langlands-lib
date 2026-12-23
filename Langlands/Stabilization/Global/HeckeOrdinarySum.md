# Stable subtraction in the ordinary specialization

For a quasisplit connected group, compare Arthur's stable term in
*The endoscopic classification of representations*, §3.2, pp. 134–135,
with the distribution of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.8, pp. 1216–1217, at trivial
automorphism and twisting character.

`HeckeDiagram.OrdinaryStep` describes one comparison on a component.
The ordinary test and the compact adelic test have the invariant
character dictionary of `HeckeDictionary` at every nonnegative radius.
The Mœglin–Waldspurger side has semi-finite invariant coefficients $d$
and an exhaustive proper family with the spectral inputs and compatible
imaginary sizes. Each side has matching representatives at its chosen
level. The finite lists of active proper classes correspond by a
bijection preserving the two endoscopic weights.

`HeckeRegroup.Evaluation` records a spectrum with norms, coefficients and
test. `Aligned` requires each active source with its stable coefficients
and test to occur as the evaluation of a corresponding comparison on
the lower group, where the coefficients come from `stableCoefficients`.
The ordinary test at this lower step must be the matching representative
for the corresponding class. This is an inductive condition on the
data. In particular, the comparison of stable trace values is a conclusion.

`HeckeOrdinarySumStatement` uses `HeckeRegroup.Laws` for the spectral
summation, decomposition and transfer statements, together with the
component, proper subtraction and ordinary dictionary statements and
the inputs of the connected diagram. In an aligned comparison the
ordinary residual on the test $f$ at radius $t\geq 0$ equals the
corresponding piece of the stable coefficients. The resulting sum is
$$
 \sum_{t\geq 0} S^G_{\mathrm{disc},t}(f)
 = SI^G_{\mathrm{disc}}(\varphi).
$$
Here the right side is `stableDiscrete` evaluated on the adelic test
$\varphi$, taking the invariant distribution to be the trace of $d$.
The assertion uses `HasSum` over the nonnegative reals. Realizing
aligned data for a given group and central projection remains a
hypothesis of the comparison.
