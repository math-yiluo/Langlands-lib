# Real simple-reflection normalization of a flat section

Assume the number field contains a primitive \(n\)-th root of unity and the
covering coefficient group is killed by \(n\). Let \(d\) be the real-place
data of the root power Hecke character \(\chi\) of the inducing character
\(\omega\) at adjacent indices \(i,j\). The base point has orthogonal
component at the chosen place.
Conjugating a rotation by that component gives another orthogonal matrix.
The rotation can therefore be moved to the right of the projected base
point as an adelic standard compact element. Right compact invariance of the
Iwasawa norms makes the flat height constant along the rotation orbit.
`iwasawaNorm_inclusion_mul_of_mem_unitaryCompact` proves this invariance
for left multiplication by any orthogonal matrix at the chosen place.

`kpRealFlatNormalization` uses the real cotangent chart with a lift of the
upper root subgroup and the corresponding positive torus and rotation
lifts. Along an affine line in the space of parameters, it divides the flat
family by its height at the base point to recover the common angle
amplitude. The two induced transformation laws from `kpRealAngleCovariance`
give its torus weight and odd endpoint cancellation. The cotangent chart
then compares the integral at every parameter with the integral on that
line at the same local exponent, multiplied by the entire height factor.

The local exponent is \(u=d.\mathrm{exponent}/n+\nu_i-\nu_j\).
The normalization is holomorphic on \(n\operatorname{Re}(u)>-1\).
On \(\operatorname{Re}(u)>0\) the identity uses the reciprocal real factors
at \(n(\nu_i-\nu_j)\) and \(1+n(\nu_i-\nu_j)\). The real angle calculation
and root power normalization come from Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§I.6 and §II.1.
