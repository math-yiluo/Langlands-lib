# The arithmetic multiplicity at a rational point

Let $i:I\to G$ be a morphism of connected reductive groups over a number field,
surjective on algebraic fundamental groups, and assume `Singular.IsElliptic`.
Let $W$ be `Singular.kottwitzGroup`, $C$ the cokernel of the map on the two
dual-centre localization kernels, and $R$ the relative Hasse kernel of $i$.
Write $\tau$ for `Singular.relativeTamagawa`, the dual-centre expression.

In `Parameter.Relative`, `order` and `ratio` give finiteness of $W$ and
$$
\frac{\lvert C\rvert}{\lvert W\rvert}=\frac{\tau(G)}{\tau(I)}.
$$
`RelativeEllipticity` turns the ellipticity hypothesis into the invariant
torsion test for `Parameter.tamagawa_order`. `TwistEquiv` converts the twist
cardinality to $\lvert W\rvert$. The localization kernels and maps in that
count agree by definition with their singular counterparts. The group $W$
contains the identity, so division by its finite order is valid. Positivity of
$\tau(I)$ and `HasseCharacters.relative_order` then give `relative_count`,
which proves finiteness of $R$ and the real identity
$\tau(I)\lvert R\rvert=\tau(G)\lvert W\rvert$.

Suppose $i$ represents the full centralizer of a rational section $x$ in a
specified geometric class. `rationalFibre` is the fibre of localization at
that section. `fibreCharacters` composes a choice of the equivalence in
`Elliptic.adelicFibre` with the relative duality given by the natural Hasse
character family. This construction only needs the centralizer hypotheses.
Under the two arithmetic hypotheses above, `multiplicity` gives both
normalizations and equates the finite rational fibre size with $\lvert R\rvert$.
The hypotheses on the fundamental group map and ellipticity follow, for
example, from `EllipticPresentation.surjective` and `Relative.of_presentation`.

`fourier` uses `NaturalFibre.project` on the transporter description of the
adelic fibre. In the sum against the inverse character at any specified class
$d$ in $C$, only terms with obstruction $d$ survive, with scalar
$\tau(G)\lvert W\rvert/\tau(I)$. The support finiteness and the formula
for the phases are hypotheses. The argument starts with a rational point and
makes no inference about a geometric class with empty rational fibre.
