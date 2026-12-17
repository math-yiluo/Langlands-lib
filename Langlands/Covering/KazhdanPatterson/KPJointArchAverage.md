# The spherical correlation on the infinite factor

For a number field and a smooth compactly supported test $\varphi$ on the
infinite adelic $\mathrm{GL}_2$, `kpJointArchTest` is the full compact
average of `correlation β φ`. Here $\beta$ is the Haar measure used in the
operator integral. The compact averages use probability measure as in
`KPArchFullAverage`.

For a unitary representation $\pi$ write $P$ for orthogonal projection
onto the vectors fixed by the standard infinite compact. Then
`kpIntegratedKernel_fullAverage` proves
$$
  \pi(\operatorname{fullAverage} f) = P\pi(f)P.
$$
Indeed the compressed operators agree by `projected_fullAverage`.
Left invariance of the averaged function and Haar measure imply that its
operator has fixed image. Right translation by a compact subgroup element
preserves the Haar measure by
`NormalizedAverage.map_mul_right_eq_self_of_isCompact`. Using the right
invariance of the averaged function gives $B\pi(k)=B$ for its operator
$B$. Unitarity now puts the image of the adjoint in the fixed subspace too.
Thus $B$ commutes with the projection and $PBP=B$.

`kpJointArchSquare.integrated` applies this identity to the ordinary
ambient action and the correlation. It realizes the compressed operator
of `KPJointLinearTail` as integration against a single smooth compact test,
leaving the finite factors untouched.
