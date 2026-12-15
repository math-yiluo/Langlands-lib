# Density of rays from the rank-one wall

`positiveWallRays` consists of the elements \(l\exp(tH_\alpha)\) for
\(t>0\) and Cartan elements \(l\) at which the fixed roots are exactly
\(\pm\alpha\). This set is introduced to extend the local comparison
in `CayleyAdjacentCharacters` to the entire regular part of the original
Cartan. The argument applies to a connected group with compact inverse
Cayley Cartan and adjacent positive systems as in that comparison.

The kernel of the real root is compact, so every real root is proportional
to it. Reducedness leaves only the pair \(\pm\alpha\). To see why a compact
element of the original Cartan fixes this pair of root vectors, take a
compact-regular point in the common face of the adjacent chambers. It
lies in the kernel, so the compact element centralizes it. The compact
centralizer result puts the element in the exponential of the inverse
Cayley Cartan. Its adjoint action therefore fixes the compact direction
of the root triple as well as the coroot. Taking their bracket and then
a linear combination gives the positive root vector. Generic Cartan
shifts now approximate the compact element by points fixing precisely
this root pair. Continuity of multiplication and exponentiation gives
`mem_closure_positiveWallRays` for each positive parameter.

In the Cartan polar decomposition the split part lies on the coroot
line, since its component in the root kernel belongs to both eigenspaces
of the Cartan involution. Regularity excludes parameter zero. The root
reflection fixes the compact factor and reverses the sign of the
parameter. Hence every regular point has a conjugate in the closure of
`positiveWallRays`.

`eq_add_of_hasAdjacentWallValues` evaluates the tube identity at zero
tangential coordinate. Uniqueness of limits extends the resulting
identity to regular points of the closure, and invariance of the three
regular characters transfers it back to the original point. This
argument only concerns the given Cartan and its conjugates.
