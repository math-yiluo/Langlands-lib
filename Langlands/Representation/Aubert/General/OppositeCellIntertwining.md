# Opposite-cell intertwiners for arbitrary representation universes

In the setting of [volume-normalized classes of opposite cells](OppositeCellClasses.md),
the construction does not depend on the universe of the representation
space. `oppositeCellClassIntertwining` is the intertwining map for an
inducing representation in any universe, and
`oppositeCellClassIntertwining_apply` gives its value at a factored level.
When the representation space lies in the universe of the group,
`oppositeCellClassHom` is the same map as a morphism of smooth
representations, and `oppositeCellClassHom_apply` gives its values.

If \(K\) is a factored compact open level and \(P\cap K\) fixes \(t\) under
the normalized inducing action, the map sends \(t\) to the class of its cell
section in the normalized \(U\)-Jacquet module divided by `oppositeCellVolume μ K`.
The finite-index relation makes this independent of the level. The change
in volume under Levi conjugation cancels the normalized induction and
Jacquet characters under the opposite modulus balance.

See Renard, `renard-2026-representations-groupes-reductifs-padiques`,
VI.9.6, equation (VI.9.6.1), French edition dated 9 July 2026,
printed pp. 201–205.
