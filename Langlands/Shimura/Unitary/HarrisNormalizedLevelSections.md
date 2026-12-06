# The normalized adelic level set

`CentralSimpleUnitaryData.NormalizedLevelSet` is the product of the
quotient of the absolute-multiplier-one real group by its unitary
subgroup and the quotient of the finite adelic group by the compact open
subgroup \(U\). The rational similitude group acts by left multiplication
through its normalized diagonal on both coordinates. This normalization
retains the real multiplier sign.

The two right classes of a normalized adelic point form its
`normalizedLevelPoint`. Two points have the same right classes exactly
when their quotient lies in `normalizedLevelOpen U`.
`normalizedLevelPoint_cover` and `normalizedLevelPoint_separate` use the
double coset relation to show that the chosen representatives of
`NormalizedChartIndex U` meet every rational orbit exactly once.

`stabilizer_normalizedLevelPoint` identifies the stabilizer at \((t,g)\)
with `rationalChartSubgroup U g`. The finite coordinate gives the
condition \(\gamma_f\in gUg^{-1}\). For such an element, the compact
level forces the real multiplier to have absolute value one, and the
real normalization acts as the identity on the rational diagonal
element. The real coordinate is fixed precisely when the conjugate by
\(t\) has multiplier one. Conjugation preserves the multiplier, and the
rational multiplier embeds into the real units, giving the rational
multiplier-one condition. This uses the compact-level normalization
formula from `HarrisCompactArithmeticComponents`.
