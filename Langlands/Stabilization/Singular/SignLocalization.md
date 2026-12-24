# Local signs from one global boundary

Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983),
pp. 291–292 and 297, uses the boundary of an inner twist, a character of the
center and Brauer reciprocity to obtain the product of signs. This module states
the cohomological step with the data on geometric points given explicitly.

A `SignPresentation` over a Galois extension $\Omega/F$ consists of a group
$H$ acted on by the Galois group with locally constant orbit maps, a locally
constant lift $u$ with central defect, and an invariant character $\chi$ of
$Z(H)$ with values in $\mathbb Z^\times$. `HasSign` reads the degree two class
of $\chi(u_\sigma\,\sigma(u_\tau)u_{\sigma\tau}^{-1})$ with coefficients in
$\Omega^\times$ as $+1$ for zero and $-1$ otherwise.

`P.IsRestriction Q φ` requires an equivariant homomorphism $\psi$ from the
first group to the second along the continuous Galois homomorphism $\varphi$.
The characters agree on central elements whose images are central. For a fixed
element $d$ of the second group and a locally constant central cochain $t$,
the second lift must have the form
$$u'_\sigma=t_\sigma d^{-1}\psi(u_{\varphi(\sigma)})\,\sigma(d).$$

`SignLocalizationStatement` asserts uniqueness and existence of the sign, value
$+1$ for the trivial character, and invariance under this relation along the
identity. Over a number field with separable closure and chosen embeddings into
algebraic closures of the completions, assume the sign at every finite and
infinite place comes from such a restriction of one presentation along the
corresponding decomposition homomorphism. Then only finitely many finite signs
are negative and the product over all places is one. The global argument uses
the two-torsion **class**, without identifying its zero test with a product of
local zero tests. The statement leaves the realization of these data for
reductive groups to a separate geometric argument.
