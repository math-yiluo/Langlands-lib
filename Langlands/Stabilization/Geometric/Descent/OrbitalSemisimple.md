# The semisimple class of an orbital distribution

In James Arthur, *A stable trace formula I. General expansions*, §1,
pp. 16–19, a distribution in the orbital subset of the basis has an
associated semisimple class. Here the relation `HasSemisimpleClass` in
`OrbitalClasses` is shown to determine a unique class, including for a
nontrivial central torus and for conjugators restricted by the height.

For a tuple of local components $j$, `JordanPair G j x s` means that
$s_v$ is the semisimple part of $x_v$ at each place in the finite set.
By `JordanPart`, $s$ is unique. If $z$ is a tuple in the central torus
and $h$ a tuple of conjugators, the semisimple part of $zhxh^{-1}$ is
$zhsh^{-1}$.

Suppose that $d$ is a semisimple class associated to $c$, with lifts
$x_0,s_0$ as in `HasSemisimpleClass`. The lemma `mem_iff` identifies
$d$ with the set of semisimple parts of all points of $c$. Indeed, for
a point of $d$ use the same translate and conjugator on $x_0$ as on
$s_0$. Conversely any point of $c$ comes from such a translate and
conjugator, and uniqueness identifies its semisimple part with their
application to $s_0$. The right side of the characterization only
depends on $c$, giving equality of any two proposed classes.

`Character.OrbitalClass.semisimpleClass` selects the unique class. By
`DistributionBasis.semisimple_orbital` it agrees with the class attached
by any distribution basis. For a `RationalOrbit` this is exactly the
orbit of its localized rational semisimple representative. If this
representative is one, its localization is one as well, proving that
the orbital index belongs to the unipotent subset of the basis.
