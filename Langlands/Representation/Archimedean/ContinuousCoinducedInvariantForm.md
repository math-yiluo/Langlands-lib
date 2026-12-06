# The invariant form of continuous coinduction

For a closed subgroup \(P\) of a locally compact second-countable group \(G\),
a compact factorization \(G=PK\) gives a continuous compactly supported
weight whose integral along every left \(P\)-fiber is one for right Haar
measure on \(P\). The compactness follows from the uniform support property
of `exists_continuous_isNormalizingFunction` applied to \(K\).

Multiplying a continuous coinduced section by the square root of this
weight gives an \(L^2\) function. The map to \(L^2\) is injective. Equality
of two weighted sections almost everywhere is equality everywhere by
continuity and positivity of Haar measure on open sets. In every fiber the
weight is positive somewhere, and covariance determines the section
values from that point. The \(L^2\) norm is bounded by the supremum of the
section on the compact support of the weight times the \(L^2\) norm of
its square root. This gives continuity for the compact-open topology.

Suppose the inducing action scales squared norms by the modular character
of \(P\), and Haar measure on \(G\) is right invariant. Then
`lintegral_modularEquivariant_mul_right` gives invariance of the squared
norm integrals. Polarization gives the invariant positive form
`coinducedInvariantPositiveForm` on the continuous coinduced
representation.
