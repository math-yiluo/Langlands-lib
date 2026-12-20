# Proof of the inductive case (b) of the scalar equation (⋆)

Module `Langlands.Endoscopy.CoTempered.JacquetCaseBProof`. The theorem `jacquetCaseB` proves
`JacquetCaseBStatement` (module `JacquetCaseB`), the implication of Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, arXiv:2410.13504, §7.5, conditional on `Parameter.SumGammaStatement`
(multiplicativity of normalized gamma factors on block-diagonal sums, module `Parameter.SumGamma`).
Throughout, `X`, `Y`, `C` and `J : JacquetDataB X Y C` are as in that statement and
`hB : C.CaseB`.

## Auxiliary lemmas

- `lengths_congr`, `upperNeighbor_congr`, `lowerNeighbor_congr`: the lengths of a class in a
  multiset of blocks, and hence the neighbours `d₊`, `d₋` of Lemma 7.1.3, depend only on which
  blocks occur, not on their multiplicities.
- `JacquetBlocks.correction_residualB_odd`: for odd `m = m_{φ}(ρ ⊠ S_d)`, the correction sign of
  Lemma 7.1.2 is the same for `φ` and for `residualB φ ρ d m`. At odd lengths the sign depends
  on the parity of `baseCount`, the number of blocks over a class counted with multiplicity;
  `balanceB` shows this number changes by `0` (when `d > 2`, the `m - 1` copies are lowered) or
  by `m - 1`, which is even (when `d = 2`, the copies are deleted).
- `StarFactors.ratio_with`: the quotient `StarFactors.ratio` of `X.D.factors` with `ψ₀` and
  `φ_{π₀}` replaced is the quotient of the normalized gamma functions of the replaced
  parameters. It is proved by case analysis on the record and on its quadratic lift, after
  which both sides agree by definition.
- `sigmaFinTwo a b`: the bijection `(Σ i : Fin 2, Fin (![a, b] i)) ≃ Fin a ⊕ Fin b`, sending the
  summand `0` to the left and the summand `1` to the right.
- `IsBlockSum.normalizedGamma_eq`: the two-summand case of `SumGammaStatement` for the relation
  `IsBlockSum φ φ₁ φ₂` of `Parameter.BlockSum`. Given `g φ(x) g⁻¹ = reindex e e (fromBlocks
  φ₁(x) 0 0 φ₂(x))`, take the family `φs = (φ₁, φ₂)` over `Fin 2` and the index bijection
  `(sigmaFinTwo N₁ N₂).trans e`. Reindexing `blockDiagonal' (φs · x)` along `sigmaFinTwo` gives
  `fromBlocks φ₁(x) 0 0 φ₂(x)` (entrywise), and multiplying the conjugation identity by `g` on
  the right gives the hypothesis `g φ(x) = reindex (blockDiagonal' (φs · x)) g` of
  `SumGammaStatement`. Its gamma conclusion, with `Fin.prod_univ_two`, is
  `γ(φ) = γ(φ₁) γ(φ₂)` at every point.

## Derivative vanishing (`deriv_none`)

For a tempered representation `σ` whose parameter contains `φ₀` and whose character agrees on
the blocks of `φ₀` with that of a representation `τ` for which Lemma 7.1.2 gives
`X.p₀ = correction · gen τ`, condition (4b) forces `D^{(m)}_{ρ₁|·|^x}(σ) = 0`. The proof uses
the vanishing criterion `S.Criterion` (Theorem C.4.3): when `d = 2` the sign condition gives
`gen σ (ρ₁, 2) = -1`; when `d ≥ 3`, `ρ₁ ⊠ S_{d-2}` occurs and the sign condition with the equal
corrections at `d` and `d - 2` gives `gen σ (ρ₁, d) ≠ gen σ (ρ₁, d - 2)` (the character values
square to one).

## The smaller parameter and the character transport

`residual_spec` applies `S.OddRule prev` (Theorem C.4.4 (1)) to `σ₀ = π̂₀`, whose top
derivative vanishes by `deriv_none`, and identifies the resulting representation with
`σ₀' = π̂₀'` through `J.residual`. Hence `param_eq : Y.φ₀ = residualB X.φ₀ ρ₁ d m`, so
`φ₀' = φ₀ - (ρ₁ ⊠ S_d)^{m-1} + (ρ₁ ⊠ S_{d-2})^{m-1}`, and the characters agree on the blocks of
`φ₀'`. `mem_iff` (from `JacquetBlocks.mem_residualB` and `C.lower`) shows that `φ₀` and `φ₀'`
have the same blocks. `p₀_eq` combines Lemma 7.1.2 on both sides, the character transport and
`correction_residualB_odd` into `Y.p₀ c e = X.p₀ c e` on the blocks of `φ₀'`, the identity
`⟨·, π₀'⟩_{ψ₀'} = ⟨·, π₀⟩_{ψ₀}`.

## Decrease of the measure (`n_lt`)

With `X.degree`, `Y.degree`, `J.dim_eq` and `param_eq`, the inequality
`Y.D.factors.n < X.D.factors.n` is `JacquetBlocks.lt_residualB`, using `dim ρ₁ > 0`, `m > 1`
and `d ≥ 2`: the dimension drops by `2 (m - 1) dim ρ₁`.

## Ambient values (`ambientValue_eq`)

If `s_u` is trivial for `X`, it is trivial for `Y` (`J.type`) and both ambient values are `1`.
Otherwise `J.sign` supplies the settings of Lemma 7.1.3 and `neighborSign` (module
`NeighborSign`) evaluates `⟨s_u, π⟩_ψ` and `⟨s_u, π'⟩_{ψ'}` in its three cases.

1. `ρ_GL ⊠ S_e` occurs with `e ≥ 2α + 1`: both values are `p₀(ρ_GL, d₊)`; the neighbours agree
   by `upperNeighbor_congr` and `mem_iff`, and the values by `p₀_eq`.
2. Otherwise, if `ρ_GL ⊠ S_e` occurs with `e < 2α + 1` or `2α + 1` is even: both values are the
   formal value at `d₋`; the neighbours agree by `lowerNeighbor_congr`, and the values by
   `p₀_eq` or both equal `1` at the formal length zero.
3. Otherwise `2α + 1` is odd and `ρ_GL` does not occur in `φ₀`; then `ρ_GL ≠ ρ₁`. The Aubert dual
   `π̂` has parameter `φ₀ + (ρ_GL ⊠ S_{2α+1})^2` and restricts to `π̂₀` on `φ₀`, so `deriv_none`
   and `S.OddRule prev` apply to `π̂`; with `JacquetSignB.ambient` the result is `π̂'`, whose
   character agrees with that of `π̂` at `ρ_GL ⊠ S_{2α+1}`. Lemma 7.1.2 for `π` and `π'`
   (`Setting.pairing`), with `correction_add_pair` and `correction_residualB_odd`, gives
   `⟨s_u, π⟩_ψ = ⟨s_u, π'⟩_{ψ'}`.

## Gamma quotients (`ratio_eq`)

Write `G` for the Artin representation of `ᶜψ_GL` and `γ(·)` for
`normalizedGamma F E (G ⊗ ·) ψ_E μ`. By `IsBlockSum.tensor` and
`IsBlockSum.normalizedGamma_eq`, the four relations of `J` give
`γ(φ_{ψ₀}) = γ(K) γ(Pup)`, `γ(Pup) = γ(Plow) γ(Q)`, `γ(φ_{ψ₀'}) = γ(K) γ(Plow)` and
`γ(φ_{π₀}) = γ(φ_{π₀'}) γ(Q)` at every point. On a punctured neighbourhood of `0`,
`γ(Q) ≠ 0` (`normalizedGamma_eventually_ne_zero`, module `TemperedProduct`), and cancelling
`γ(Q)` gives `X.D.factors.ratio = Y.D.factors.ratio` there. This is the computation on p. 132,
where the quotient of the two ratios is `1`.

## Conclusion (`equation`, `jacquetCaseB`)

`StarData.Equation` is `ExtendsAtZero` of the ratio with the value `ambientValue` for even `b`
and `ambientValue / residualValue` for odd `b`. The ratios agree near `0` (`ratio_eq`), `b` is
unchanged (`b_eq`, from `J.factors`), and the values agree (`ambientValue_eq` and
`J.residualValue`). So a holomorphic extension for `Y` is one for `X`. `jacquetCaseB` returns
`n_lt` and `equation`.
