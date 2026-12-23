# From opposite roots to signed permutations

For the inversion products of the twisted transfer factor,
`RootOrientation` describes an action on all roots commuting with
opposition and a choice of one positive root in each pair. This provides
the [signed action](SignedEnlargement.md) used for the enlargement in the
comparison of Mœglin–Waldspurger I.6.3(13).

`select` takes a root to the positive member of its pair. The permutation
on positive roots is obtained by acting and then selecting. The sign at
$i$ is negative when $g^{-1}i$ is outside the positive set. Selecting
before applying a second group element changes the second sign precisely
when the first sign was negative. This proves the composition rule.

`Evaluation` provides equivariant roots and coroots on the whole set,
with inversion upon passage to the opposite root. Restriction to positive
roots gives `coordinates`. For an equivariant parameter $t$ with
$t_j/t_{-j}=\alpha_j(v)$, `Lift.lifts` proves the required transport
formula. On inversions the positive value is carried to $t_{-j}$.

`Evaluation.onFull` and `Lift.onFull` extend the construction across a
previous [enlargement](TorusEnlargement.md) by using the original point
projection and the inclusion of the original cochain group. Both are
equivariant by triangularity. `inversion_onFull` shows that the new
inversion product has trivial coordinate in the previous auxiliary group.
