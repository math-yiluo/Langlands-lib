# Deriving the local Fourier bounds in split types B and C

`Langlands.Endoscopy.SplitBC.splitHowe` proves `SplitHoweStatement`.
The argument supplies an ingredient for the expansion used in AGIKMS,
Appendix D.4, pp. 188–189.

Two steps work for a matrix group over a finite extension of the
base field, acting by conjugation on a linear subspace of matrices.

* `Tempered.matrixMixedChart` applies `Generic.exponentialBounds`
  to the subspace inclusion and the faithful matrix representation.
  Finite dimensionality gives completeness for the matrix operator
  norm. `mixedChart` turns the differential estimate on the product
  into the uniform estimate for right translation. Conjugation is an
  algebra automorphism and commutes with the exponential by
  `map_exp_sub_one`. Applying the chart formula at both arguments
  proves equivariance on the overlap.
* `Tempered.matrixHowe` uses `Generic.nilpotentFiber` to express the
  cone as the fiber over the value at zero of a continuous invariant
  map obtained from characteristic polynomial coefficients. Choose
  \(p\in F^\times\) of norm less than one. The powers of \(p\) tend to
  zero, as do the squares \(t_k^2\). For an invariant pairing and the
  specified character identity, `conicCharacter` gives conic
  vanishing for these dilations. The shell descent hypothesis combines
  this with lattice invariance to give the two bounds.

For the split groups the matrix action is the adjoint action. Cancelling
the inner inverse factors and cycling the trace proves invariance of
the scaled trace pairing. Additivity (`adjoint_add`) and commutation
with scalars (`adjoint_commutes`), both from the module `SplitShellProof`,
make the adjoint action a distributive action commuting with \(F\);
conjugation fixes zero because the zero matrix absorbs both factors.
Applying the two steps with `splitShell` gives the conclusion.
