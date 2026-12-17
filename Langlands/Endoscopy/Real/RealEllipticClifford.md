# Spin lifts in the paired basis

`EllipticClifford.vector` realizes the complex covering used by
`EllipticExponential.Covers` with the Clifford group of lifts in
`Langlands.LinearAlgebra.CliffordSpinLift`. This is a coordinate specialization
of the spin covering discussed there. It supplies the complex group and vector
map in the elliptic calculation. Surjectivity on real points is a separate
question.

On the complex vector space indexed by the two copies of `Half m`, set
\[
 Q(x)=\sum_i x_{L_i}x_{R_i}.
\]
The polar pairing is \(\sum_j x_j y_{j^{\rm swap}}\). Pairing with a single
coordinate vector reads off the opposite coordinate, which proves
nondegeneracy. In particular, the coefficient of each paired entry of the
polar form is one. This normalization makes the two corresponding Clifford
generators have anticommutator one.

`Spin m` consists of the Clifford lifts of this quadratic form. Taking the
matrix of the linear part gives `vector m`. Its determinant is one, and
preservation of the quadratic form gives the column equations of
`EllipticFiltration.Isometry` by polarization. Conversely, expand two vectors
in coordinates and use the column equations to recover preservation of the
polar form. Evaluating on the diagonal and dividing by two recovers \(Q\).
A matrix of determinant one is invertible, so the lifting theorem over the
algebraically closed field \(\mathbb C\) gives `covers`.

For `kernel`, choose an orthogonal basis for the polar form. Nondegeneracy
implies its diagonal entries are nonzero, so the quadratic values are units.
The Clifford kernel theorem for this basis identifies the lifts with trivial
matrix as the images of the scalar square roots of unity. In the reverse
direction scalar lifts have identity linear part by construction.
