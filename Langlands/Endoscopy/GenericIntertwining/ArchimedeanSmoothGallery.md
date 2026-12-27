# Holomorphy on smooth vectors along a gallery

`MeromorphicFamily.SmoothHolomorphic` asks that every scalar coefficient in
the fixed pictures at \(x\) and \(wx\) be holomorphic on the family's regular
open set. The input is an arbitrary smooth vector. The test is a linear
functional continuous for the smooth induction topology. This strengthens
the tests on compact-finite vectors used in `ArchimedeanGallery`.

For a compact representative carrying one parabolic to the other, the
fixed-picture left translation is constant. For a normalized wall family
the result follows from `Continuation.meromorphic_smooth_normalized` under
the same height, unitarity, multiplier and regularization hypotheses.

`Product.smoothHolomorphic_join` propagates the property through a product
under the admissibility hypotheses for the join, unitarity of the inducing
representation and `RegularOnImaginary` for the second factor. Give the
two factors independent variables \(s,t\) on the common regular set.
Holding \(t\) fixed gives a continuous test on the first factor by composing
the original functional with the representative correction, the two flat
transports and the second operator. Holding \(s\) fixed gives a fixed smooth
input for the second factor and a linear change of parameter. Hartogs's
theorem in `differentiableOn_diag_of_separately` now gives holomorphy on
the diagonal. `inPicture_join` identifies that diagonal with the product.

`SmoothHolomorphic.meromorphic` derives meromorphy in the sense of
`IsMeromorphicOn` when the family is `NormalizedBy` a continuation times
a meromorphic scalar and the source is unitary. Specialization gives
equality of operators on the dense open overlap with this direct product.
The smooth coefficients of the direct integral supply local denominators.
Restriction to the overlap followed by `enlarge_scalar` transfers these
denominators to the family with its chosen regular open set. This argument
does not assert cancellation of all poles.
