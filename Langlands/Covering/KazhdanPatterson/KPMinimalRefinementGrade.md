# Irreducibility of a refinement at the least Jacquet scalar

`HasKPUniformRefinementBlockScalar` means that each fine block of a selected
coarse block has a scalar action at the chosen scalar power, and that these
scalars all have the prescribed modulus.

Let an irreducible genuine representation have a weak support with a
least scalar modulus cut at one block of a two-block covered Levi.
Assume the product calculus, the availability of cochain-one cocycle
comparisons in positive rank, and fixed comparisons for the coarse
and fine Levis.
Suppose relative normalized induction from a refinement of that Levi
occurs as an actual subquotient of the Jacquet module. The input of the
relative induction is nonzero and genuine. In the chosen coarse block,
there is one fine block per entry of the least part of the support, and
the scalar powers of all those fine blocks act with the least modulus.
Then the relative induction is irreducible.

`isIrreducible_refinedCoveredInduction_of_minimalScalarJacquet` uses
`refinedCoveredInduction_blockScalarPower_action` to compute the
coarse modulus as the product of the fine moduli. It identifies the
relative induction with normalized induction in the standard Levi
family, which gives nontriviality. In those coordinates the modulus is
the required power of the least modulus, so
`isIrreducible_of_minimalScalarJacquetSubquotient` applies.

This combines the scalar cut and the scalar calculation for relative
induction in a form applicable to geometric-lemma pieces. The covered
Jacquet filtration is from Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear
group over a non-archimedean local field*, Proposition 5.7, p. 1071.
The selection of a common-endpoint Jacquet piece follows the type of
support computation in Mínguez and Sécherre, *Représentations lisses
modulo ℓ de GL(m,D)*, §7.3.3, pp. 853–854.
