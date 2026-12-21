# Interpolation on finite families of stable rows

This is a local consequence of the stable orbital sums and the character
convention in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, I.2.4, pp. 34–35. It concerns the regular rows used in the
transfer problem of I.4.11, pp. 95–96.

Over a nonarchimedean local field of characteristic zero let $d_i$ be a
finite family of regular auxiliary points. Assume each projection has a
`RegularModel` and that the stable data are coherent and convergent.
`Stable.interpolate_regular_iff` says that a single test has stable
orbital values $b_i$ at all these points exactly when
$$
b_j=\chi(c)^{-1}b_i
$$
whenever $c$ belongs to the rational central kernel and $c d_i$ is
geometrically conjugate to $d_j$. The family may have repetitions.
The necessity follows from [stable covariance](StableCovariance.md).

For sufficiency, `Auxiliary.rowSetoid` identifies indices related by such
a central translation and geometric conjugacy. Take one index from each
quotient class. For these indices `Stable.separated_of_regular` chooses
a rational representative in each stable sum. If two representatives
project to rationally conjugate points, lift the conjugator by
surjectivity and use the kernel description to relate the two indices.
They coincide by the choice of representatives of the quotient. Within
one stable class, [the stabilizer calculation](TransitionClass.md)
using the regular model downstairs and semisimplicity upstairs forces
the lifted conjugation to identify the points. Uniqueness in the
rational transversal then gives the isolation needed for
[separated interpolation](StablePeak.md). The
[discriminant is nonzero](AdjointPower.md) at every chosen representative.

`Stable.interpolate_regular` applies separated interpolation with the
whole space as the open set. For any initial index, transport the value
from the selected index of its class by stable covariance. The prescribed
values transform by the same character, so the one test works throughout.
