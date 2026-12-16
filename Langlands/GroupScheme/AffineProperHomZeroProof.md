# The image of a smooth connected affine group in a proper group

`Langlands.GroupScheme.affineProperHomZero` proves
`AffineProperHomZeroStatement`. Let \(f:G\to H\) be a homomorphism over an
algebraically closed field \(k\), with \(G\) smooth, connected and affine
and \(H\) proper. Neither group needs to be commutative.

The scheme-theoretic kernel of \(f\) is normal and is closed because \(H\)
is separated. Smoothness makes \(G\) locally of finite type, so
`algClosedNormalQuotientExistence` gives an fppf quotient \(q:G\to Q\)
with \(Q\) affine and locally of finite type. The kernels of \(q\) and \(f\)
agree as subgroup functors on all schemes over \(k\). This allows the kernel
to be nonreduced. By `IsFppfQuotient.smooth_target`, \(Q\) is smooth.
Surjectivity of \(q\) gives connectedness of \(Q\).

The two inclusions of kernels play different roles.

* Since \(f\) kills the kernel of \(q\), `FppfHomDescent.existsUnique_hom`
  factors \(f\) uniquely as \(d\circ q\) for a homomorphism \(d:Q\to H\).
* A point of \(Q\) killed by \(d\) lifts locally along \(q\) to a point of
  \(G\) killed by \(f\), hence by \(q\). Thus the original point is the unit.
  This is the argument in `FpqcHomDescent.mono_of_kernel_range_le`, which
  makes \(d\) a monomorphism. It applies because \(q\) is quasi-compact,
  as \(G\) is quasi-compact over \(k\) and \(Q\) is separated over \(k\).

Both groups \(Q\) and \(H\) are separated and of finite type over \(k\),
so `finiteTypeMonomorphism` makes \(d\) a closed immersion. Thus \(Q\)
is proper, and smoothness makes it reduced. Apply
`affineMap_eq_constant_of_proper_connected_reduced` to the identity map
of \(Q\), using affineness of its target and evaluating at the unit
\(e_Q\). For the structure map \(p_Q\) this gives
\(\operatorname{id}_Q=e_Q\circ p_Q\). Since \(d\) preserves the unit,
\(f=d\circ\operatorname{id}_Q\circ q=e_H\circ p_G\), the zero homomorphism.
