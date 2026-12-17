# Whittaker comparison for an exchange of two tempered blocks

This is a conditional specialization of the reduction in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 1.8.1 p. 27, Proposition 2.1.7 p. 38 and
Lemma 2.2.1 p. 39. It retains the maximal scalar even when the permutation
does not stabilize the data.

## Models and inputs

Take the two blocks of sizes $k$ and $N-k$ over a `PadicField`, with
$0<k<N$. Let $J,R$ be rational families on the block models with both
parameters and blocks exchanged on the target. `TwoBlock.Presentation`
requires the inversion factors, the unnormalized integral in the convergence
chamber for the self-dual measure, the cleared normalization, and regularity
of the normalized presentation at zero. `BlockModels.atParameter` takes the
value of a presentation, passes to the parabolic models, and undoes the
tensor permutation there. Thus the target is induced from the conjugate
Levi action on the **original** tensor space, using the signed Weyl lift.

`Lift.Evaluations` collects a source Jacquet continuation, a family of target
Whittaker functionals with the same character, and three analytic inputs.
`TwoBlock.Evaluations` specifies these for the line $(z,0)$, with the
following requirements on the evaluations of the transported maps.

* Near a point $s$ of the continuation domain, off $s$, the equation
  $\gamma(z)\Omega_{w,z}(J_z f)=\Omega_z(f)$ holds on every section. Here
  $\gamma$ is `TwoBlock.gamma` for the given pair polynomials and epsilon
  monomial.
* The evaluation after $J$ on each flat section is meromorphic on that domain.
* The evaluation after $R$ on each flat section is continuous at zero.

The source continuation includes flat lifts and agreement with a Jacquet
integral on an open region. Identifying the target family with the required
Jacquet continuation, imposing the pinned Whittaker data on the Levi and
proving the coefficient equation for those choices are separate matters.
No assertion of existence or uniqueness of these analytic data is made here.

## Result and proof

Assume irreducible tempered blocks and the reciprocal polynomial of the dual
pair. With $P$ and $D$ denoting the two reciprocal evaluations as in
`TwoBlock`, `TwoBlock.scaled` gives the following equality of linear forms.
$$ \frac{P(1)}{D(1)}\,\Omega_{w,0}\circ R_0 = \Omega_0. $$
`TwoBlock.whittaker` obtains `Lift.WhittakerEquation` if $P(1)=D(1)$.

Indeed, the gamma expression is meromorphic. Tempered pole-freeness gives
$P(1)\ne 0$, so the polynomial for $P$ is nonzero. The proportionality
from `Presentation.normalization` passes through the linear transport by
`atParameter_smul`. This supplies `Lift.Comparison` and the coefficient germ
continues to zero on every flat section. `Lift.Comparison.scaled` applies
`LocalCoefficientGerm.specialize` with the limit of the **product** of the
coefficient and normalizer, here given by `TwoBlock.tempered_limit`. Flat
lifts give the result on the full induced space. Finally $D(1)\ne 0$ makes
the ratio one under the extra equality.
