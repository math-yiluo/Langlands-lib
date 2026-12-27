# Kernels and diagonal values for the exceptional tests

The reflection method developed here for the comparison motivated by
Mœglin–Waldspurger I.6.3 (13) needs the action of the centralizer of a
reflection on the common kernel of paired roots. For the slice calculation
assume a multipliable direction, an adjacent chamber, a diagram twist
preserving the original absolute simple roots, and the absolute torus
cover and paired coordinates of `DiagramAdjacentTori`. The character
permutation of the differential is the diagram permutation or its inverse.

`same_value` applies the differential formula at a point in its kernel.
The projected root values are constant around each twist cycle. The
single-orbit theorem for restriction fibres gives equality on an entire
fibre. `folded` applies this to every reoriented signed coroot, since each
is killed by the differential. `diff_kernel` uses preservation of the
fibre to show that the differential carries the simply connected common
kernel to its adjoint counterpart.

`Pulls` requires transport of each absolute character and its restriction
by the given actions. `stable` uses the single inversion in the adjacent
chamber to see that an element commuting with the reflection fixes its
unsigned direction. A lift therefore pulls back to a lift of the same
restriction or its negative. In the latter case pull back once more by
the reflection. This restores the positive restriction and leaves the
adjoint kernel point fixed by the character action formula. Both cases
give value one on the transported point.

`slice` assembles these facts using trivial scalar action at the reflection,
the two lattice sum formulas and a signed root evaluation factoring through
the product over the single lifts. `slice_of_norm` obtains that product by
evaluating the lattice sum. Separately, `corner` uses the negative partner
action on coroots and a diagonal parametrization of the chosen signed
coroot by the highest lifts. Both constructions use the unchanged sign
at the chosen direction.
