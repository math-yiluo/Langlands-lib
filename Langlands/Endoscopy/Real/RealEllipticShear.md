# Elementary lifts for the paired orthogonal group

`EllipticClifford.shear` gives the elementary transformations used to realize
the upper and lower root coordinates of `EllipticPinning.Pinning` in the
spin group. For distinct coordinate indices \(i,j\), write \(i'\) for the
paired index and \(c_i\) for the corresponding Clifford generator. The lift
has Clifford and matrix components
\[
 u_{ij}(z)=1+z c_i c_{j'},\qquad
 M_{ij}(z)=1+zE_{ij}-zE_{j'i'}.
\]
For \(i'=j\) both components are one. A root subgroup uses distinct planes,
so \(i'\ne j\) as well.

The formula follows from the anticommutator relation in
`RealEllipticPlaneLift`. The product \(B=c_i c_{j'}\) squares to zero and
reversion negates it. Thus the even element \(u_{ij}(z)\) has inverse
\(u_{ij}(-z)\) and reversion norm one. Moving an arbitrary vector through
\(B\) gives
\[
 B\iota(x)-\iota(x)B=x_j c_i-x_{i'} c_{j'}.
\]
This difference annihilates \(B\) on the right. Expanding the product now
gives \(u_{ij}(z)\iota(x)=\iota(M_{ij}(z)x)u_{ij}(z)\). The matrix has
determinant one by factoring it into two transvections. These computations
verify the conditions on a Clifford lift.

The Clifford component determines the vector action since pairing with
coordinate generators detects all coordinates of a vector. Consequently
multiplication of the Clifford units alone proves `shear_add`. For distinct
planes `blade_triple` also proves \(B_{ij}B_{ji}B_{ij}=B_{ij}\) by commuting
paired products and reducing the two single-plane triples. This is the
matrix unit relation for the two opposite root operators.
