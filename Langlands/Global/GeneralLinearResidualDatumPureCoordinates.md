# Joint coordinates of a repeated pair of pure cusp forms

Take a presentation $D$ of a cuspidal realization $T$, with irreducible
admissible components. Fix a finite set $S$ containing its exceptional
places. At infinity let $e_0,e_1$ identify the two block spaces of
$K$-finite vectors with the corresponding density space of $T$.

`purePair_realization` expresses a product of two pure cusp forms in the
coordinates of `cuspidalJointRealization`. For inputs $p,q$ giving all
retained vectors, the formula is

$$
\Theta\left(\Lambda(\rho(g)u(p,q))\otimes
  \bigotimes_i x_i(p,q)\right)(m)
= f_p(z_0) f_q(z_1).
$$

Here $g$ ranges over the finite Levi arguments at $S$ and $m$ over the
archimedean Levi. The element $z$ is `pureLeviPoint g m`. Each entry
is the joint infinite inclusion times the corresponding finite inclusion,
so all omitted components are identities. The two functions are the
`poleEqualPureVector`s of the same presentation $D$.

* `pureFinitePair` gives $u(p,q)$ in `PurePairSpace`, the tensor over
  $S$ of the pairs of finite coordinates. `purePairAction` gives $\rho$
  by the block tensor representation at each place.
* `purePairInsertion` gives $\Lambda$. It regroups the pairs into two
  tensors over $S$ and applies `pureFiniteInsertion` to each. This inserts
  the finite tensor stage in the restricted product and maps it into the
  finite part of $T$ by the presentation equivalence.
* `pureInfiniteFactors` transports each of the two vectors through the
  inverse of its block identification. `pureInfinitePair` takes their
  tensor $x_i(p,q)$ at that place.

The formula follows from the action on an elementary restricted tensor.
The finite inclusion is trivial outside $S$, hence acts on the chosen
stage. The tensor interchange formula and the action on a pair give
`purePairInsertion_action`. The joint realization on pure tensors then
splits into two evaluations. In each, the block equivalence cancels the
inverse identification, and `allPlaceTensorEquiv_finite` turns the finite
action into right translation of the evaluation point. This calculation
requires only linear equivalences for $e_0,e_1$.
