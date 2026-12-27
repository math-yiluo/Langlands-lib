# Ambient root hyperplanes above transverse zeros

Fix a maximal ideal $q$ of the normalized first chart of a finite toral
lift, with contraction $p$ on the cover. `FiniteLift.SimpleWall q i`
(with the lift understood) requires that the only ambient roots vanishing
modulo $q$ be $\pm\alpha_i$, and that the integral value of $\alpha_i$ have
order one there.

Assume transversality, invertible ambient Weyl order and that the first
chart parameter is outside $p$. If the reduced discriminant vanishes at
$p$, `FiniteLift.ambientWall_of_transverse` gives such a root and proves
the condition for every vanishing root. `FiniteLift.endoscopic_iff_of_wall`
identifies membership of $i$ in the endoscopic subsystem with vanishing of
the endoscopic discriminant at $p$. By `FiniteLift.inertia_iff_of_wall`,
cover inertia is trivial exactly when $i$ lies outside this subsystem.

## Proof

Write $a$ for the endoscopic discriminant and $b$ for the resultant
on the first chart. The ambient root product agrees with $a b^2$ up to a
sign by `ambientDiscriminant_factorization` and the generic lift equation.
The vanishing of the reduced discriminant gives two possibilities by
`Transverse.chart_cases`.

| Simple zero at $p$ | Other factor | Ramification index | Order of $a b^2$ at $q$ |
| --- | --- | --- | --- |
| $a$ | $b\notin p$ | $2$ | $2$ |
| $b$ | $a\notin p$ | $1$ | $2$ |

The first index uses `ramification_eq_two`, the second
`ramification_of_endoscopic`. `SimpleZeroAt.map_order` computes the order
of the extended principal ideal using the ramification index. Additivity
of multiplicities and the unit sign then give a double zero in both rows.
Apply `DoubleZeroAt.rootWall` to the ambient datum.

Finally the endoscopic product belongs to $p$ exactly when an endoscopic
root vanishes at $q$. Either sign of a root belongs to the subsystem if
the other does, by closure under reflections. Thus a single vanishing pair
determines whether the endoscopic product vanishes. Combine this with
`transverse_inertia_iff` to obtain the inertia criterion.
