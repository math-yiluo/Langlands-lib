# Cutting stable tests on strong rows

`LocalMatching.Saturated U` means that a strong auxiliary row in $U$
remains in $U$ after central translation by a rational point of the kernel
and geometric twisted conjugation to another strong row. This condition
is derived from the symmetries of stable orbital integrals in the setting
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.4 (pp. 34–35) and I.4.11(i) (pp. 95–96). It also holds for the
complement, by translation by the inverse central element.

Suppose the projected geometric classes of two rows meet. Choose lifts
$y,z$ of a common point in the respective geometric classes. Then
$zy^{-1}$ lifts from a rational point of the central kernel. Translating
the first conjugacy by this element and composing with the reverse of the
second proves `projectedClass_collision`. Thus the union $V$ of the
projected classes of members of a saturated $U$ meets the projected class
of a row exactly when that row belongs to $U$, in which case it contains
the entire projected class.

In characteristic zero, `Saturated.exists_cut` assumes $U$ is clopen in
the strong rows and the nonzero set of the stable test $g$ projects into
the strong norm locus. On this open nonzero set each point is a regular
lift by `Auxiliary.regular_of_strong`, giving a continuous map to the
strong rows. Membership of the projection in $V$ is therefore locally
constant there. `StableSpace.restrictTest` cuts by $V$ without enlarging
the nonzero set. Its orbital formula preserves the stable orbital sum on
$U$ and gives zero on all other strong rows. No openness of $V$ in the
ambient group is required.
