# Inner classes of realizing isomorphisms for matrices conjugating the L-groups: proof

The module `Langlands.Stabilization.Elliptic.InnerRealizationProof` proves
`Langlands.Stabilization.Elliptic.innerRealization : InnerRealizationStatement`.

## The statement

[`InnerRealizationStatement`](InnerRealization.md) has the setting of
[`InnerRealizationDualStatement`](InnerRealizationDual.md): quasi-split groups `H` and `H'` over a
number field `F`, dual models `M` and `M'` in matrix L-groups `𝒢, 𝒢' ≤ GL_n(ℂ) × Γ` with dual groups
`D, D' ≤ GL_n(ℂ)`, and isomorphisms `e, e' : H ≅ H'` that realize matrices `x` and `x'` on maximal
tori. The two statements have the same conclusion: `e'` is `e` followed by an inner automorphism
of `H'` over the algebraic closure of `F` exactly when, for some `h ∈ D'`, conjugation by `x' x⁻¹`
agrees on `D'` with conjugation by `h`. They differ in their hypotheses on `x` and `x'`.
`InnerRealizationStatement` asks that conjugation by `(x, 1)` and by `(x', 1)` carry `𝒢` onto `𝒢'`.
`InnerRealizationDualStatement` asks only that conjugation by `x` and by `x'` carry `D` onto `D'`.

## The proof

`conj_mem_dual_iff_of_conj_eq` proves that the first hypothesis implies the second. It holds for an
arbitrary group `W` in place of the Galois group. The dual group of a matrix L-group `𝒢` is
`{y | (y, 1) ∈ 𝒢}`, the preimage of `𝒢` under `MonoidHom.inl`. Suppose
`(x, 1) 𝒢 (x, 1)⁻¹ = 𝒢'`, and let `y ∈ GL_n(ℂ)`. Then `(x y x⁻¹, 1)` lies in `𝒢'` exactly when
`(x, 1)⁻¹ (x y x⁻¹, 1) (x, 1) = (y, 1)` lies in `𝒢` (`Subgroup.mem_pointwise_smul_iff_inv_smul_mem`
and `ConjAct.toConjAct_smul`). So `x y x⁻¹ ∈ D'` if and only if `y ∈ D`.

`innerRealization` applies `innerRealizationDual` (module
[`InnerRealizationDualProof`](InnerRealizationDualProof.md)), with the dual-group hypotheses that
`conj_mem_dual_iff_of_conj_eq` gives for `x` and `x'`.

## Source

Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §7.6, p. 631.
