# Adjacent pairs along a multipliable direction

This derived calculation prepares the folded rank-two matrices in the
reflection approach to the normalization comparison motivated by
Mœglin–Waldspurger I.6.3 (13). Assume that the twist preserves the original
absolute simple roots (`hb`) and that the indivisible restriction $r$ is
multipliable. Each highest lift then restricts to $2r$.

`WallPairs.ofMultiple` uses `double_fibre_pair` to choose two ordered
summands over $r$ for each highest lift. The root and coroot sum identities
hold simultaneously. The two summands are simple in an adjacent chamber
by `AdjacentChamber.simple` when that chamber is given.

`adjacent` computes the Cartan entry between partners as $-1$. A summand
determines its partner by uniqueness of a neighbour in the fibre, and
thus determines its highest lift and its position in the pair. This is
`leg_injective`. The same uniqueness and the fibre bounds make entries
between different pairs zero.

`legs` compares any decomposition with the chosen one by showing that
both chosen indices exhaust the two-element set `parts`. `covers` uses
the union of these sets to locate every lift of $r$. Consequently any
permutation preserving restrictions and root sums sends pairs to pairs,
allowing an exchange of their two entries. `permutes` identifies the
target pair using the same permutation on the highest lifts.

Each summand pairs to one with the highest coroot in its pair and to zero
with all the others. The transposed calculation is identical at the level
of Cartan entries. The two sum formulas for `wallReflection` therefore
send the summand to the negative of its partner, on both lattices.
