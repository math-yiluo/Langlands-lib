# Extension of scalars and the Frobenius coefficient map

`inverseImageExtendScalarsIso_frobenius` compares the canonical absolute-Frobenius identification of an étale module sheaf with its pullback before and after extension of coefficients. The proof takes adjoint mates under the inverse-image/direct-image and extension/restriction adjunctions. On direct images the absolute-Frobenius identification is given by restriction along the canonical map of étale objects. Restricting scalars leaves these maps on sections the same, which gives the equality of mates.

`frobeniusCoefficient_extendScalars` applies this comparison to a scheme over a finite field and a map \(F_j\) above the \(j\)-th power of its Frobenius. The proof uses compatibility of scalar extension with the inverse-image square, naturality along the projection to the finite-field model, and the absolute-Frobenius comparison. This identifies the maps `frobeniusCoefficient` after extension of scalars.
