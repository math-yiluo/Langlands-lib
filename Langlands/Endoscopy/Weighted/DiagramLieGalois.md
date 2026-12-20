# Galois action and restriction of the transfer parameter

`DiagramLieGalois R U s` records the actions on the diagram, a
`DiagramTransport` for each element of the splitting field Galois group,
and the compatibility of the coefficient charts. The barred endoscopic
action `b` preserves the base. The original torus lift is induced by the
ambient root datum action. In the quotient chart the character action is
the quotient action with its Weyl correction. The covering map `C.e`
intertwines the matching action `U.original` with `R.act`. For the transfer
parameter `s` the data include its transformation by a central term and a
twisted coboundary, in additive notation for complex units.

The result `fixed` identifies the original lift on `C.g y` with `C.g`
of `R.act` on `y`. Both lie on the fixed lattice. By
`DiagramIsogeny.π_injOn_fixed` their projections suffice. Testing against
all quotient characters gives equality using `R.dual` and the transpose
relation between the actions on weights and coweights. Consequently
`restriction` transports restricted roots by the ambient root permutation,
and `lift_f` gives the action on the image of the simply connected torus.

`kappa` restricts `s` along `T.f`. For a rational semisimple point with the
specified centralizer roots, folding puts the image of each barred coroot
in the original coroot lattice. The central term therefore vanishes on the
image of `T.f` and the coboundary vanishes there by twist invariance.
`DiagramAmbient.dualPoint_fixed` then gives Galois invariance for the
matching action. These deductions use compatibility of the given diagram
and do not assert existence of its Galois data.
