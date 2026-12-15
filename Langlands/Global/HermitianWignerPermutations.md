# Permutations of Hermitian Wigner tests

`FrameWignerSpace` is the subtype of tests satisfying `IsFrameWignerTest`.
`FrameWignerCovariant` relates a permutation $g$ of these tests and a
permutation $M$ of phase space. It asserts the simultaneous identity
$|W(gf)(Mp)|=|W(f)(p)|$ for all tests $f$ and phase points $p$.
This convention makes the order of composition the same on both spaces.
The identity passes to products and inverses by substitution.

The three generator identities are derived from the Wigner covariance
formulas for a simple algebra.

* At an invertible level, Fourier transformation acts with phase rotation
  $(x,y)\mapsto(-y,x)$. The square of the transform reflects the test by
  `frameFourier_inversion` and conjugation of the character. Thus its cube
  supplies the inverse. The residual phase in `phaseWigner_fourier` has
  norm one.
* For involutions of the second kind, positive normalized dilation by $t$
  acts with real phase scaling by $(1/t,t)$ and fixes finite coordinates.
  The inverse uses the reciprocal scale, and `phaseWigner_dilation` gives
  the identity.
* Modulation is inverted by negating both functionals. With the angular
  real parameter written as $2\pi u$, the forward shear adds the polar
  shift from `phaseWigner_modulation` to the frequency coordinate.

These are identities for the generators, without any assertion of an
arithmetic reduction theorem for their products.
