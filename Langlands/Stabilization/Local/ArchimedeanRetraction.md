# Retraction of the idèle classes onto a complex factor

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, p. 1253, extend the local splitting character into a complex
torus equivariantly. In the real case they reduce to three types of torus
action. A retraction gives a common extension procedure for these types.

Let $w$ be a complex place of a number field $E$, and let
$j:\mathbb C^\times\to C_E$ denote `RealInversion.atComplex` at $w$.
Write $\nu$ for the normalized absolute value on idèle classes.
`Retracts` requires a continuous homomorphism $r:C_E\to\mathbb C^\times$
to satisfy $r(j(z))=z$ and $|r(x)|^2=\nu(x)$.

`ArchimedeanRetraction.Statement` asserts that such an $r$ exists at any
complex place. It also asserts that if $E/F$ is quadratic and $w$ lies
above a real place, one may impose $r(\sigma x)=\overline{r(x)}$ for
the nonidentity automorphism $\sigma$. Thus a continuous local character
can be extended by composing it with $r$, preserving equivariance in the
quadratic case.

The retraction formulation is derived from the character problem in X.9.
Its angular coordinate is motivated by the inversion action on the image
of $z\mapsto z/|z|$. The square in the radius condition accounts for the
multiplicity of a complex place in the product formula.
