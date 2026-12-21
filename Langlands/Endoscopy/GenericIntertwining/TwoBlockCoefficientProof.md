# The signed two-block GL coefficient formula (proof)

`twoBlockCoefficient` proves `TwoBlockCoefficientStatement.{u, v}`, the local coefficient formula
in the proof of AGIKMS v3, Lemma 2.2.1 (§2.2, p. 39), on the two induced models and on a right
half-plane. For irreducible tempered blocks `π₀`, `π₁` of sizes `k`, `N - k` and the Jacquet
families `Ω`, `Ω'` of the two inductions,
`γ(s₀ - s₁) Ω'_(ws)(source (J f)) = Ω_s(source f)` for every intertwining integral `J` of the
signed transposition, whenever `Re(s₀ - s₁)` is large.

## Reduction to Shahidi's block shape

The statement is about `twoBlock N k`, with block sizes `![k, N - k]`. The module
`TwoBlockCoefficientShahidi` proves the formula for `Shahidi.twoBlocks (m+1) (n+1)`, with sizes
`![m+1, n+1]`. The two shapes agree when `k = m+1` and `N = m+n+2`, but not definitionally: the
second size of `twoBlock (m+n+2) (m+1)` is the truncated difference `(m+n+2) - (m+1)`.

`twoBlockCoefficient_literal` states the formula for a shape `⟨2, ![a, b], hpos, hsum⟩` with
arbitrary literal sizes `a`, `b`, in the form of `twoBlockCoefficient_shahidi`. There `ω` is any
functional of the block tensor product, without the Whittaker and nonvanishing hypotheses of
the statement, and `Pd ≠ 0` is an added hypothesis. The proof writes `a = m+1` and `b = n+1` (both are positive), substitutes `N = m+n+2` (from `hsum`),
and writes the blocks as `twoBlockFactors (π 0) (π 1)`. The shape is then definitionally
`Shahidi.twoBlocks (m+1) (n+1)`, and `twoBlockCoefficient_shahidi` applies.

`twoBlockCoefficient` applies `twoBlockCoefficient_literal` with `a = k` and `b = N - k`. This is
the definition of `twoBlock N k`. The functional is `ω.val`. The hypothesis `Pd ≠ 0` comes from
`TwoBlock.shifted_ne_zero`: for tempered blocks the reciprocal L-value `Pd(q^{-1})` is nonzero,
which a zero polynomial would contradict.
