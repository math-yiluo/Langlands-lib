# Logarithmic decay from transfer expansions

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.3.6, pp. 965–968, treat the elliptic and induced terms
of the endoscopic theta map separately. VIII.4.4 (6), pp. 975–978,
uses the estimates for the two theta maps to control the weighted
difference. Compare Arthur, *A stable trace formula III*, §4, proof
of Lemma 4.3(a), pp. 56–57. Here the inputs are the two types of
`Twisted.SpectralExpansion` and the [ordinary tower](TowerDecay.md).

## Elliptic and induced terms

Let $q$ be an almost compact orbital class on a Levi source $M$.
Write $e$ for an identification of the logarithmic height group
with a full lattice $\Lambda\subset V$. For a functional $T$ on
compact orbital classes write
$$
  c(x) = T\big(q_{e^{-1}(x)}\big), \qquad x\in\Lambda.
$$
`decreasingSequences` is the submodule of sequences with bounded
$|l(x)|^k |c(x)|$ for every real linear form $l$ and nonnegative
integer $k$. This formulation also works on a subgroup of an
ambient space without a chosen norm.

* For `EllipticExpansion`, apply the equality of the sum of dual
  transfers with $T$ to a single component. The matching equation
  gives $c(x)=\sum_j\pi_j(\Phi_j(x))$. For each $j$ this summand
  vanishes outside $\Gamma_j$ and decreases rapidly on $\Gamma_j$.
  `rapid_ellipticExpansion` restricts by zero to $\Lambda$ and sums.
  Only decay is needed, so the argument does not use uniqueness of
  the decomposition under twists or the rational extensions.
* For `ProjectedTerm`, `Projection.slice_push` identifies the trace
  of the projected slice with the sum of the lower coefficients on
  its fibre. The second coordinate $b$ takes values in a finite set
  $K$ on the support. Indeed, a component with $b(y)\notin K$ is
  zero on every regular orbital row, hence is zero in the quotient.
  Injectivity of the pair of coordinates bounds the number of
  contributing heights by $|K|$ on every fibre. `rapid_projectedTerm`
  applies `Projection.push_rapid`, which pulls a linear form on the
  target back along the projection.

The induced case allows a finite linear combination of projected
terms. `rapid_spectralExpansion` uses the submodule property and
transports the resulting bounds to the original logarithmic heights
by `rapid_from_full_lattice`. `source_schwartz_span` applies the same
submodule argument in the variable $T$.

## The measured comparison

`schwartz_measured_epsilon` concerns a measured pair with an ordinary
tower representing its ordinary maps, smooth weights at the bottom,
compatible bottom traces $\chi_i$ and a realization of `Twisted.epsilon`
with the pair's `difference`. For a fixed exceptional test $f$, each
functional under consideration must belong both to the span of the
$\chi_i$ and to the span of functionals with a spectral expansion on
the pair's endoscopic class at $f$. The two expressions can differ.

The first membership gives the ordinary estimate by
`schwartz_measured_theta`. The second gives the endoscopic estimate
by the preceding argument. The difference is Schwartz, and
`epsilon_schwartz_iff_theta` passes this to the epsilon class by the
compact correction in `Realizes`. The theorem assumes the indicated
expansions and realization. It gives the estimate on the original
source chart, including when the family is restricted to the forms
matching a central character.
