# Geometric normalizer generators on a derived cover

Work over $K=F^{\mathrm{sep}}$. Write $p=d\circ\pi$ for the map from the
simply connected derived cover $J$ to the group of a chart $C$, with
$\pi$ applied first. Use the chart's embedded torus, including its
conjugation by $C.g$. The lattice `Chart.corootModule R` is the integral
span of the functionals $\chi\mapsto\langle\chi,a^\vee\rangle$ for
$a\in R$ in the dual of the full character lattice. For a finite basis
$\beta$ of this span, `corootParameter` sends $v\in K^\times$ to the
tuple with entries $v^{[a^\vee]_{\beta,j}}$.

`FacetCoverGeneratorsStatement` asserts the existence of
`Chart.CoverGenerators` for every such chart, cover and basis. These
consist of an injective homomorphism $T$ from tuples of units into
$J(K)$, the homomorphisms $h_a$ given by evaluating $T$ on the coroot
parameters, and elements $n_a$ for all $a\in R$. Their properties are

* $p(h_a(v))$ is a chart torus point on which each $\chi$ has value
  $v^{\langle\chi,a^\vee\rangle}$.
* $p(n_a)$ satisfies `Chart.IsRootLift` at scale one, using the given
  root vector. In $J(K)$ one has $n_a^2=h_a(-1)$.
* If $p(z)$ conjugates all chart torus points into the chart torus, then
  $z=T(x)n_{a_1}\cdots n_{a_m}$ for some tuple $x$ and list of roots.

For $\sigma\in\operatorname{Gal}(K/F)$ and $z\in J(K)$, suppose the
operation $\operatorname{Int}(p(z))\sigma$ takes chart torus points into
the chart torus, with the value of $w\chi$ at the result equal to the
$\sigma$-image of the original value of $\chi$. Assume $w$ takes root $a$
to root $b$ and preserves the pairing with the corresponding coroots,
and the operation on the Lie algebra takes $X_a$ to $cX_b$. The required
formulas in the covering group are
$$
z\sigma(n_a)z^{-1}=h_b(c)n_b,\qquad
z\sigma(h_a(v))z^{-1}=h_b(\sigma(v)).
$$

This geometric statement isolates consequences expected from the preimage
torus and root identifications of `SplitPinning.DerivedCoverPinning`,
integral coroot generation `splitSimplyConnectedCorootSpan`, and the
rank-one description of reflection representatives. In particular,
scaling the positive tangent by $c$ changes the representative by the
coroot of $c$ on the left, the orientation of `rootLiftScaling` for a
change of its inverse tangent parameter from $1$ to $c^{-1}$. The
statement concerns one chart without a chosen transport table. It
imposes no compatibility with a second field.
