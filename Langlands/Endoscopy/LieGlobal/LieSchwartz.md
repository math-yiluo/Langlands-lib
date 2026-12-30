# Independence of the Lie algebra test space

`Langlands.Endoscopy.LieGlobal.LieSchwartzStatement` concerns a group
scheme affine over a number field and finite coordinates `c` on its
Lie kernel. A function satisfying `IsLieSchwartz c` satisfies the same
condition in any other finite coordinates. Moreover, `lieFourier` for
any invertible rational matrix and standard additive character preserves
the test space in the given coordinates. Neither symmetry nor adjoint
invariance of the pairing is required for this assertion.

This is an internal change of variables lemma for the convergence and
Fourier arguments of Waldspurger, *Le lemme fondamental implique le
transfert* (1997), §§10.8–10.11. The coordinates adapted to a split
torus in a chamber estimate can differ from the ones used for the
Fourier pairing. The assertion concerns membership in a function space.
It makes no assertion that the matrix of the pairing stays the same
under a coordinate change.
