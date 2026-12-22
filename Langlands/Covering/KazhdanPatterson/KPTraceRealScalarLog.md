# Scalar translation in logarithmic coordinates

Let $a$ be a unit at a real place and write $s=$ `realLogScalar hv a`
for the real number $\log|a|$, computed via `realPlaceRingEquiv`. Let
$\mathbf s$ denote the constant vector with this value.

* `model_scalar_left` shows that for any left orthogonally invariant
  function on the real general linear group, translating by the image of
  $aI$ acts as translating by the positive diagonal with log vector
  $\mathbf s$. When $a$ is negative the extra factor $-I$ is orthogonal.
* `kpInfiniteScalarLift_log` identifies the arithmetic scalar lift of
  the square with the triangular lift at $(2\mathbf s,1)$ in
  `realPlaceSpinCover`.

These formulas provide coordinates for the two translations used by
`RealScalarMatch`. To prove the second one for $a>0$, use
`real_pairing_radical` to see that the Hilbert self-pairing of $a$ is
trivial. In the Bruhat model `scalarPowerLift_eq_corrected_pow` then gives
the square of the section at $aI$. Every lift of $aI$ has this same
square, since the central kernel is killed by two. Choose the triangular
lift at $(\mathbf s,1)$, verify its projection in real coordinates and
apply the triangular multiplication law. Finally the Bruhat section at
$a^2I$ is unchanged by replacing $a$ with $-a$, as is $s$.
