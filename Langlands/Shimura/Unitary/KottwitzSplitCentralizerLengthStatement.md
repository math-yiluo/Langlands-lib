# Split ranks of centralizer models at the split charts as lengths

`SplitChartCentralizerLengthStatement` is a proposition; this module states it and does not
prove it.

## Statement

The proposition takes as premises `SemisimpleUnitsSplitRankStatement` (module
`Langlands.GroupScheme.SemisimpleUnitsSplitRankStatement`) in the two universes `{0, v}` and
`{0, max v uU}`. That statement computes the split rank of the unit group scheme of a semisimple
algebra as its length.

Let `E` be totally real, `K` a CM quadratic extension, `σ` an involution of the second kind of a
`K`-algebra `A`, `p` a prime at which every place of `E` above `p` splits in `K`
(`h : IsSplitAbovePrime E K p`), `c` an unramified chart at `p` and `D` a test datum with
unramified extension `L` of `ℚ_p` and Frobenius `φ`. Let `γ ∈ G(ℚ_p)` be semisimple
(`IsSemisimple D.geometric γ`), let `x` be stably conjugate to `γ`, and let `δ ∈ G(L)` have
ordered norm associated with `γ` (`D.IsNormOf γ δ`). Let `IF` be a connected reductive model of
the centralizer of `x` and `IU` one of the `φ`-twisted centralizer of `δ` (`CentralizerModel`,
in `KottwitzOrbitalCentralizer`). Then

- `splitRank IF.group = Module.length C_x C_x`, with `C_x = chartCentralizerAlgebra c h x`
  (module `KottwitzSplitCentralizerChart`);
- `splitRank IU.group = Module.length C'_δ C'_δ`, with
  `C'_δ = twistedChartCentralizerAlgebra D h δ` (module `KottwitzSplitTwistedCentralizerChart`).

## Why it is true

Over a commutative `ℚ_p`-algebra `R`, the points of `IF.group` are the centralizer of `x` in
`G(ℚ_p ⊗ R)` (`CentralizerModel.points`). At a split prime, `G(ℚ_p ⊗ R)` is the unit group of
`Π_{w upper} M_n(K_w ⊗ R) × R`, and the centralizer is the unit group of the commutant of the
chart value of `x`. That commutant is `R ⊗[ℚ_p] C_x`, naturally in `R`, because base change along
a flat module preserves equalizers (`twistedCentralizerBaseChangeEquiv`, module
`TwistedCentralizerBaseChange`, with the identity automorphism). The same holds for `IU.group`
over `L ⊗ R`, where the twisted commutant of the chart value of `δ` for `φ ⊗ id` is
`R ⊗[ℚ_p] C'_δ`.

`C_x` is semisimple: it is the product of the commutants of the semisimple matrix coordinates of
`x` and of `ℚ_p`. `C'_δ ⊗[ℚ_p] L` is the commutant of the semisimple norm of `δ`, so `C'_δ` is
semisimple too: the Jacobson radical of `C'_δ` extends to a nilpotent ideal of a semisimple
algebra. The premise then gives the two equalities.

## Use

The sign `(-1)^{r_x - r_δ}` of the singular orbital identity at the split charts
(`SingularOrbitalIdentityAt`, module `KottwitzSplitChartSingularParts`) compares these split
ranks. The germ identity on products of inner forms produces the matching sign from the matrix
sizes of the simple factors of `C_x` and `C'_δ`, which add up to the lengths.
