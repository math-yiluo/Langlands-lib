# Scaled root homomorphisms of the binary special linear group

For a field \(K\), distinct indices \(i,j\in\{0,1\}\) and \(s\in K\),
`scaledRoot` is the composite of multiplication by \(s\) on the additive
line with the elementary homomorphism into \(\mathrm{SL}_2\). Its formula
on a test scheme \(Z\) is
\[
 c\longmapsto 1+s_Z c E_{ij},\qquad c\in\Gamma(Z,\mathcal O_Z).
\]
Here \(s_Z\) is the image of \(s\) in global sections. Zero scaling is
allowed and gives the trivial map. In the upper pinning coordinates of
`UpperNormalizer`, the intended scalings are \(t\) above the diagonal and
\(t^{-1}\) below, for a unit \(t\). This calculation implements the
root homomorphisms used in the splitting of Langlands–Shelstad,
*On the definition of transfer factors*, §2.1.

`charValue_rootChar` evaluates the difference of two weights using the
split character lattice. The resulting character is the ratio of
the two diagonal entries. Multiplying a transvection by diagonal
matrices on either side proves `scaledRoot_equivariant` on every test
scheme. Reversing the indices negates the character.

`rationalMatrix_scaledRoot` evaluates the map on field points.
`corootChar_zero_one` identifies the positive coroot with exponent one
in the single split coordinate. The last diagonal weight is minus one,
so `rationalMatrix_corootChar` gives \(\operatorname{diag}(v,v^{-1})\)
for every unit \(v\). These formulas use the split model over \(K\).
