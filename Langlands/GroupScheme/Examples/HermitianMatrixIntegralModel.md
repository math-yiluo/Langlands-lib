# Integral point images for Hermitian matrix models

`RingModel.integralModel` takes the smooth Hermitian matrix group over a noetherian
domain \(R\) with \(2\) invertible and uses its actual base change to the fraction
field \(K\). The coefficient algebra \(S\) is finite projective over \(R\), so
flatness makes the coefficient map \(f:S\to S\otimes_R K\) injective.

An isometry over \(S\otimes_R K\) descends to an isometry over \(S\) if its
matrix and inverse matrix have entries in the image of \(f\). The lifted matrices
are inverse to each other, and injectivity reflects the Gram and determinant
identities. `RingModel.mem_map_integralPoints_iff` applies this criterion to the
image of the model's integral sections in generic matrix coordinates.

Over a local base with maximal ideal \(\mathfrak m\), the section congruence
comparison identifies the image of the principal congruence subgroup of level
\(r>0\) with the isometries whose matrices and inverse matrices differ from
the identity entrywise by elements of \(f(\mathfrak m^r S)\).
