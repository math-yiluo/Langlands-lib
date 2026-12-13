# Separation by root sums on regular powers

`kpEllipticRootTraceSeparation` proves `KPEllipticRootTraceSeparation`
**assuming** `KPEllipticRootGeometry`. The argument comes from J. Zou,
*Local metaplectic correspondence and applications*, §3.1, (3.2) on p. 9
and Remark 3.3 on p. 10 (`zou-2023-local-metaplectic-correspondence`,
SHA-256 `5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
It allows a proportionality factor in the comparison.

## Hypotheses and result

Over a characteristic-zero nonarchimedean local field containing a primitive
`n`-th root of unity with `n > 0`, in every positive rank the geometric
hypothesis asks for two facts.

* When `x ^ n` is regular elliptic, its `n`-th roots are exactly the scalar
  translates of `x` by `μ_n(F)`.
* Every open neighborhood of a regular elliptic element contains an element
  whose `n`-th power is regular elliptic.

Use the parameter-zero Steinberg family with central kernel and defect
values given by the inverse of `H`, where `H` is the Hilbert pairing or its
inverse. Twist by the determinant cocycle of parameter `c` and take a faithful
coefficient character. For any positive rank and any irreducible smooth
essentially square-integrable linear representation with scalar character
trivial on `μ_n(F)`, the function `kpLinearRootTrace` is nonzero at some
argument with regular semisimple power. If on this set the function equals
any constant times the corresponding function for a second representation
satisfying the same hypotheses, the two representations are equivalent.
The two scalar characters may be specified separately.

## Proof

The scalar translates give an injective enumeration of the elliptic power
fibre. Their discriminants are equal, their linear characters agree by the
central condition, and the corrected star is unchanged by `kpStar_scalar_root`.
The root trace therefore equals the ordinary character times
\(n\Delta(x)/\Delta(x^n)\). When both `x` and its power are regular elliptic,
`kp_power_weight_ne_zero` gives the nonvanishing needed to cancel this factor.

For each regular elliptic point take neighborhoods on which the distribution
characters have constant values. Inside their intersection and the regular
elliptic locus, the second geometric hypothesis gives a point where the power
is also regular elliptic. Local uniqueness transfers proportionality back to
the original point. Applying `eq_of_hasLocalValue_of_support` to the first
distribution and the scalar multiple of the second gives proportionality on
every elliptic test. Finally `ellipticDiscreteTraceSeparation` with a singleton
family gives equivalence. If a root trace vanished everywhere on the test set,
the same argument with multiplier zero would let the empty family span the
elliptic trace, contradicting separation.
