# Cartan length along a conjugacy class

`RealReductiveGroup.complexRegularMatrix` takes the faithful left regular
representation of the finite-dimensional real ambient algebra in an orthonormal
basis for its positive involution, and views the matrix entries in `ℂ`. The
representation carries the involution to the adjoint, compact elements to
unitary matrices and elements of the noncompact tangent space `𝔭` to
self-adjoint matrices.

`RealReductiveGroup.exists_cartanLength_le_mul_cartanLength_conj` gives a
constant `L > 0`, depending only on the group, for which
\[
  1+\sigma(s)\leq L\bigl(1+\sigma(x^{-1}sx)\bigr)
\]
for any point `s` of a θ-stable Cartan subgroup and any ambient group element
`x`. The proof uses the polar decomposition `s = k exp X` within the Cartan.
The compact factor `k` commutes with `exp X`, so the matrix of `s` is normal,
as is the matrix of its inverse. Each of their operator norms is its spectral
radius, which is invariant under conjugation and bounded by the operator norm
of the conjugated matrix.

Write `x⁻¹ s x = l exp Y` using the ambient polar decomposition. Unitary
multiplication preserves operator norms, so the two spectral radius comparisons
bound the operator norms of `exp(ρ X)` and `exp(−ρ X)` by those of
`exp(ρ Y)` and `exp(−ρ Y)`, respectively, where `ρ` denotes the matrix
representation. Real continuous functional calculus bounds the latter two
norms by `exp ‖ρ Y‖` and then gives `‖ρ X‖ ≤ ‖ρ Y‖`. Continuity of the
finite-dimensional linear maps, faithfulness of `ρ` and the trace formula for
Cartan length compare `‖ρ Z‖` with `σ(exp Z)` on `𝔭` in both directions.
Taking `L` at least one gives the displayed inequality.

The comparison is motivated by Wallach, *Real Reductive Groups I* (1988),
Corollary 8.6.3, printed p. 322, where a trace-norm inequality for a conjugate
of a diagonal matrix is used to control Cartan length along its conjugacy
class.
