# Geometric Frobenius evaluation in continuous degree one

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.3–4 and
8.1.11, uses a chosen Frobenius both in the point equation and in the
identification of first cohomology with torsion coinvariants. The choice
matters when applying a character to the resulting class.

For a finite field $k$, let $G=\operatorname{Gal}(\bar k/k)$ carry the Krull
topology. Put $\sigma=\texttt{FiniteField.geometricFrobenius}\ k\ \bar k$,
the inverse of the $|k|$-power map. `GeometricEvaluationStatement` asserts
that $\sigma$ is a generator in the sense of `IsZHatGenerator` and that for
every smooth module $A$ over a commutative coefficient ring, there exists an
additive equivalence

$$
 H^1_{\mathrm{cont}}(G,A)\simeq\big(A/(\sigma-1)A\big)_{\mathrm{tors}},
 \qquad [z]\longmapsto [z(\sigma)].
$$

The map on every continuous one-cocycle is part of the statement.
The target uses the additive torsion subgroup. The cocycle identity gives
$z(\sigma^{-1})=-\sigma^{-1}z(\sigma)$, so evaluation at arithmetic
Frobenius would change the sign in the coinvariants.

This is the finite-field specialization of the procyclic evaluation
criterion. The generator assertion uses the identification with the
profinite completion of the integers in `finiteField_absoluteGaloisGroup`
from `WeilConjectures.SixFunctors.Finite.FiniteFieldAbsoluteGalois`.
There the cardinality power map goes to the image of $1$. Taking its inverse
preserves density of powers and changes the sign in each cyclic quotient.
Injectivity of `H1Eval` and its image description then give the displayed
equivalence, with the value on classes specified by
`H1Eval_cohomology_class_apply`.
