# Compact groups of unitary matrices are cut out by complex polynomials

The module `Langlands.Group.UnitaryChevalley` proves a complex form of Chevalley's theorem
that a compact matrix group is algebraic, for compact subgroups of the unitary group
`Langlands.Endoscopy.Data.OutKernel.unitaryUnits n` of `GL_n(ℂ)`.

## Main result

- `exists_polynomial_separating`: let `C` be a compact subgroup of `GL_n(ℂ)` contained in the
  unitary group, and let `g` be a unitary matrix not in `C`. Then there is a complex polynomial
  `p` in the coordinates `Langlands.GroupScheme.GeneralLinear.Coordinate (Fin n)` (the entries
  and the inverse entries) such that `p` vanishes at every element of `C` and not at `g`.

## Proof

The real form `realify M = [[Re M, -Im M], [Im M, Re M]]` of a complex matrix gives an injective
continuous group homomorphism `ρ : GL_n(ℂ) → GL_{n ⊕ n}(ℝ)` (`ρ_injective`, `continuous_ρ`).
The image `ρ(C)` is a compact subgroup of `GL_{n ⊕ n}(ℝ)` not containing `ρ(g)`, so the real
Chevalley theorem of the Library,
`Langlands.Group.CompactMatrixZariski.exists_polynomial_separating`, gives a real polynomial
`q` vanishing on `ρ(C)` and not at `ρ(g)`.

On unitary matrices the inverse is the conjugate transpose (`inv_eq_star`), so the real and
imaginary parts of an entry `x i j` are `(x i j + x⁻¹ j i) / 2` and
`(x i j - x⁻¹ j i) / (2i)`, which are complex polynomials in the coordinates (`rePoly`,
`imPoly`). The substitution `subst` sends each coordinate of `GL_{n ⊕ n}` to the corresponding
polynomial, and `eval_aeval_subst` shows that for unitary `x` the value of `aeval subst q` at
`x` is the value of `q` at `ρ(x)`. Hence `p = aeval subst q` vanishes on `C` and not at `g`.
