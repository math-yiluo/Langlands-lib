# Vanishing constant terms of the residual trace test function

The module `Langlands.BaseChange.ResidualTraceCuspidal` (namespace
`Langlands.BaseChange.ResidualTrace`) proves that the function `testFunction γ₀ ϖ χ` of
`Langlands.BaseChange.ResidualTraceTest` is a cusp form in the sense of
`HasVanishingConstantTerms` (module `Langlands.BaseChange.CuspForm`). The hypotheses are:
`F` is a nonarchimedean local field, `ϖ` is a uniformizer, `χ` is a nontrivial additive
character of the residue field, and `γ₀` is an integral `n × n` matrix (`n = m + 1`) whose
reduction is invertible and has an irreducible characteristic polynomial over the residue
field. The argument is internal to the Library: one translation along the unipotent radical
multiplies every constant term by a character value `χ(t₀) ≠ 1`. The hypotheses cannot simply
be dropped. For example, over `ℚ₂` with `ϖ = 1`, `γ₀ = ((0, -1), (1, -1))` and `χ` nontrivial,
the constant term along the upper unipotent radical at `x = γ₀`, `y = 1` is a positive Haar
mass. The same holds in rank two with `γ₀ = 1`, whose reduction has a reducible characteristic
polynomial.

## Results

- `exists_unipotent_phase_eq`: let `F` be a field with a valuation, `ϖ` a uniformizer and `γ₀`
  an integral `n × n` matrix whose reduction has an irreducible characteristic polynomial. Let
  `B` be a block shape with at least two blocks, `x ∈ GL_n(F)` and `t₀` a residue class. Then
  some `u₀` in the unipotent radical `B.unipotentSubgroup F` has the following property. Its conjugate `a = x u₀ x⁻¹` has integral inverse, `a - 1` is
  small, and `resOf (ϖ⁻¹ tr((a - 1) γ₀)) = t₀`.
- `hasVanishingConstantTerms_testFunction`: under the hypotheses above,
  `HasVanishingConstantTerms (testFunction γ₀ ϖ χ)`.

## Proof of `exists_unipotent_phase_eq`

The Iwasawa decomposition (`GeneralLinear.Iwasawa.exists_upperTriangular_mul`) writes
`x⁻¹ = b k` with `b` upper triangular and `k ∈ GL_n(𝒪)`. Put `δ = k γ₀ k⁻¹`. It is integral and
its reduction is conjugate to that of `γ₀`, so `(reduce δ).charpoly` is irreducible. By
`IrreducibleCharpoly.not_irreducible_charpoly_of_blockUpper`, `reduce δ` is not block upper
triangular. Hence some entry `δ_{qp}` with `q` in a later block than `p` has nonzero residue.
Choose an integral `t` with residue `t₀ / resOf δ_{qp}` (`exists_resOf_eq`) and let `w` be the
transvection `1 + c e_{pq}` with `c = ϖ t`. Then `w` lies in the unipotent radical, and so does
`u₀ = b w b⁻¹`, since `b` lies in the parabolic subgroup. Moreover
`x u₀ x⁻¹ = k⁻¹ w k`, so `a - 1 = k⁻¹ (c e_{pq}) k` is small and `a⁻¹ = k⁻¹ w⁻¹ k` is integral.
Finally `tr((a - 1) γ₀) = c δ_{qp}`. Dividing by `ϖ` and taking residues gives
`resOf t · resOf δ_{qp} = t₀`.

## Proof of `hasVanishingConstantTerms_testFunction`

The test function is locally constant, hence continuous, and has compact support
(`hasCompactSupport_testFunction`). Fix a block shape `B` with at least two blocks, a Haar
measure `μ` on `U = B.unipotentSubgroup F`, and `x, y`. The map `u ↦ x u y` is a closed
embedding of `U` (`isClosed_unipotentSubgroup`), so `u ↦ f(x u y)` is continuous with compact
support and integrable.

For the vanishing, choose `t₀` with `χ(t₀) ≠ 1` and take `u₀` from `exists_unipotent_phase_eq`.
Left invariance of `μ` (`integral_mul_left_eq_self`) replaces `u` by `u₀ u`. Since
`x u₀ u y = a (x u y)` with `a = x u₀ x⁻¹`, `testFunction_mul_left` gives
`f(x u₀ u y) = χ(t₀) f(x u y)`. So the integral `I` satisfies `I = χ(t₀) I`, and `I = 0`.
