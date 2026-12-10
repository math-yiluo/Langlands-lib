# The Weyl sum for a compact Cartan

Evaluate the two Weyl character identities with the same integral shift on
the common Cartan. In the full Weyl denominator, partition the factors
using `HermitianCartanRootData.positiveRoots`. The compact factors and
the shift monomial give the compact denominator. The other factors are
the product over the positive part of the grading.

The full denominator evaluated after a Weyl translation is the determinant
sign times its original value. Regularity makes that original value
nonzero, so the noncompact factor is nonzero at every translated point.
After multiplication by the original full denominator, each quotient is
the compact alternant at the translated point times the translation sign.

The determinant of a compact Weyl element agrees with the determinant
of its full Weyl action because the actions are conjugate by the lattice
identification. The unique factorization `c j * w` reindexes the sum of
signed compact alternants as the full alternant. The full character identity
and cancellation of the denominator finish the proof.

The implementation applies the integral-shift trace form of Weyl's character
formula to both representations. The character formula is Milne,
*Algebraic Groups* (2017), Theorem 22.52, printed p. 480, with the
characteristic-zero hypothesis in the errata. The use of the noncompact
root factors on the compact Cartan is as in Labesse, *Pseudo-coefficients
très cuspidaux et K-théorie* (1991), §2, printed pp. 609–611.
