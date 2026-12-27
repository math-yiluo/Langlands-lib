# Paired torus coordinates in both degrees

This module derives the adjacent coordinates used for exceptional
reflections in the approach to the normalization comparison motivated by
Mœglin–Waldspurger I.6.3 (13). Start with a multipliable direction $r$,
the ordered pairs `p` of `WallPairs`, an absolute torus and its `Cover`.
`InDatum` lists the root and coroot sum identities, the partner Cartan
entry and orthogonality across pairs. When the original twist preserves
`D.simple`, `geometric` and `dual` verify these conditions for the ambient
datum and its flip.

`chars` evaluates the members of a chosen side of all pairs.
`cochars` multiplies the corresponding coroots at a tuple of parameters.
`InDatum.cartan` evaluates one through the projection of the other. The
product collapses to a single coordinate, giving a square for the same
side and an inverse for opposite sides. These four identities define
`Adjacent` structures `sc` and `ad` for the simply connected and adjoint
tori. Their evaluations agree under projection.

`highest` combines the two coroot products by the lattice sum identity.
`highest_value` combines the two root tuples in the other degree. Hence
triviality on both members implies triviality on every highest lift. With
the based twist hypothesis, `kernel_iff` identifies the adjoint kernel
with the common kernel of all absolute lifts of $r$ by coverage of the
pairs. Under the specified lattice actions `fixed_sc` and `fixed_ad` use
the highest lifts to prove that the reflection fixes the respective
kernels, using the full simply connected action for `fixed_sc`.
