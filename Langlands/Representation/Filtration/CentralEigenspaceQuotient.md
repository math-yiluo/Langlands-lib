# A quotient supported on a single central eigenspace

Suppose a central element acts on the grades of a finite filtration by
distinct scalars. A surjective intertwiner onto a representation on
which that element acts by one of the scalars restricts to a surjection
on the corresponding eigenspace. For each preimage, apply the
Lagrange projector for that scalar. The projector acts by the identity
after applying the intertwiner, so the projected vector is still a
preimage.

The eigenspace is equivalent to the corresponding grade by
`CentralEigenspaceSplitting`. When the grade has the same finite
composition length as the quotient, additivity of `repLength` forces
the kernel of the restricted map to have length zero. The restricted
map is then an intertwining equivalence.
