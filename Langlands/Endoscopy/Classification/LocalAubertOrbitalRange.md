# Induction up to the co-tempered step at one degree

This is an internal application of [bounded p-adic induction](PadicAssembly.md)
and the [co-tempered row principles](LocalAubertCoPrinciples.md) to the ranges
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Hypothesis
1.10.4 and Theorem 1.10.5 (pp. 32–33), Hypothesis 5.1.1 (p. 97) and
Theorem 5.4.1 (pp. 102–103).

`BeforeCo` requires full row data through each strictly smaller degree and
the earlier global inputs and spectral comparisons in `PadicPrior` strictly
below the given degree. At the top degree it asks for the tempered rows,
including those for other groups of equal standard degree. `tempered` joins
the two ranges. `of_pure` permits the use of `PureRowsThrough` for the lower
rows when the top degree is at most four. The extra compatibility of dual
dimensions enters only when that top degree is four, since a lower degree
of three is then possible.

`PadicCoPrinciples.belowCo` applies `through` at each smaller index using
`padicStages` and `ordinaryInductionTrace`. The strict inequality lets the
proof first restrict `PadicPrior` to the smaller bound, then apply it at that
bound itself to finish the two late comparisons. This supplies the complete
induction conclusions below the target, including the case of an empty
lower range.

`orbitalAtTop` obtains the early steps and applies the component boundary.
The auxiliary data for the requested group may use the resulting two
hypotheses and the lower conclusions. They provide a place and a family
with `PadicOrbitalRows`. The theorem applies `stage` at those witnesses and
returns `PadicOrbitalStage` together with the lower conclusions, restricted
comparison and proper Levi packets. The top degree requires no mixed or
late step. The row principles and the specified local and global inputs
remain hypotheses.
