# Integral transport over a splitting field of the Levi torus

`RationalLie.SplitToralTarget` records that a given torus inclusion is
split maximal and represents the scheme centralizer of a Lie vector $z$.
Suppose the ambient group has a reductive integral model, and the torus
inclusion extends from a relative torus over the integers. If the normalized
discriminant factor of $z$ equals one, `SplitToralTarget.direction` constructs
an integral cocharacter satisfying `UnitToralDirection`.

Indeed the generic cocharacter lemma for split tori realizes the torus
centralizer as the centralizer of one cocharacter. The maximal torus is
self-centralizing. Extend the cocharacter to the integral torus and compose
with the given map of models. Generic compatibility identifies the two
centralizers required for `UnitToralDirection`.

For a local Levi with `ToralModel` and a valued extension $E/F$ of local
fields, `LocalLevi.ToralModel.improve` starts with a Levi Lie vector $x$
whose ambient image is integral and whose Levi discriminant has order zero.
Assume the pinned Levi torus splits over $E$ and represents the full
centralizer of $g\cdot x_E$ for a Levi point $g$ over $E$. Then a Levi point
$k$ over $E$ with integral ambient image satisfies $k\cdot x_E=g\cdot x_E$.

The lattice condition first passes to the Levi by the closed immersion
criterion in `ToralLeviModel`, then to the extended model by base change.
The discriminant extends by the scalar extension formula in `ToralDeterminant`
and is invariant under conjugation. Its order remains zero because both
valuation comparisons with one are preserved. This argument allows
ramification. Maximality descends from the pinned geometric torus to $F$
and persists over $E$. Apply the direction construction over $E$ and
`UnitToralDirection.exists_integral_diagonalizer`, then map the resulting
integral Levi point into the ambient model.
