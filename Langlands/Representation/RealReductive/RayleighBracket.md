# Shrinking Lie brackets and the obstruction to unit eigenvectors

Work in a trace-orthonormal adapted basis \(Y\) of the real Lie algebra.
Let \(T_i=z\,\pi(1\otimes Y_i)\), where \(\pi\) comes from an action of
the complex universal enveloping algebra. The definition
`rayleighBracketConstant` sums the absolute values of all structure
constants \(c_{ij}^k\) computed in trace coordinates.

The Lie homomorphism identity and `repr_eq_lieTraceForm` give
\[
[T_i,T_j]u=\sum_k (z c_{ij}^k) T_k u.
\]
Any word in the operators preserves complex scalar multiplication.
Consequently if \(J\) is real linear with complex homogeneous seminorm
and \(\|J w(T) T_k u\|\le M\) for all \(k\), the triangle inequality
bounds \(\|J w(T)[T_i,T_j]u\|\) by
\(|z|\,\mathtt{rayleighBracketConstant}(Y) M\).
This proves `bracketBound_of_scaled_action`.

`false_of_scaled_rayleigh_eigenvectors` applies this estimate to the
inclusion of a Rayleigh system and a varying auxiliary test. Assume the
scales tend to zero, the tests satisfy the auxiliary energy inequality,
the center acts by scalars, and every fixed inverse adjoint translate
satisfies the lower estimate of `unitFilter_eq_bot_of_translatedRayleighEnergy`.
Unit eigenvectors of the scaled sum of squares with eigenvalues tending to
one and test values tending to zero would make the unit filter nontrivial
by `tendsto_unitFilter_of_eigenvectors`. This contradicts that trace
obstruction. The argument is an internal consequence of these two results.
