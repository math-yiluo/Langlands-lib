# Geometric blocks of semisimple support classes

For the ordinary orbital representatives of Arthur, *A stable trace formula
I. General expansions*, §2, (2.6), and *A stable trace formula II. Global
descent formulas*, §1, (1.4), `GlobalCentralTorus.Character.blockOf c`
selects the geometric block determined by an ordinary semisimple class
$c$ modulo the common torus. The block here is precisely `stablePart`
from `DistributionBasis`. Its relation is geometric conjugacy of lifts
through frames at each place of $S$.

The frame composition law implies that each diagonal map is the identity.
It also proves symmetry and transitivity of geometric conjugacy, by
transporting the conjugating elements through a frame. Compatibility with
the common torus allows multiplication of the two points by the same
central element. One may also conjugate the second point independently.

To compose two relations on ordinary classes, write the two intermediate
lifts as central translates of conjugates of one representative. If the
translations are $t,t'$ and the conjugators are $g,g'$, use the translation
$t't^{-1}$ and the conjugator $g'g^{-1}$ to pass from the first lift to
the second. Apply the same translation to the initial lift, which leaves
it in its ordinary class. The pointwise argument now gives transitivity.
Symmetry and transitivity show that two blocks sharing a class coincide.
Reflexivity then identifies every block containing $c$ with `blockOf c`.

In particular `InvariantTerm.pairOrbit_block` follows from the semisimple
class calculation in `PairOrbit` and the support condition `liesOver` of
the basis. It uses the same level and boundedness assumptions as `pairOrbit`.
