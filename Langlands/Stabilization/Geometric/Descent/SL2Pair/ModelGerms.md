# Regular germ matching and the two singular lifts

Use the [quarter-turn slice](ModelSlice.md) and [orbital ratios](OrbitalRatios.md).
The ordinary regular germs use Arthur, *A stable trace formula I*, §1,
(1.4) and (1.6), as in [JordanGerms](../JordanGerms.md). The comparison
below isolates a local input motivated by the basis construction of
*A stable trace formula II*, §1, pp. 11–14 and descent in §4, pp. 55–56.

Let $S$ contain the essential places. Take the ordinary bases $D,E$ for
the pair and the model, regular normalizations $N,M$ and singular lift
measures with ratios $a,b$. For $z\in\mathbb C^\times$,
`OrbitalRatios.Normalized` requires the following implication for every
pair of tests $f,t$. Suppose that on the simultaneous regular locus,
eventually as $y$ tends to one,

$$I_N(s\iota(y),f)\,r_M(y) = I_M(y,t)\,r_N(s\iota(y)),$$

where $I$ denotes an ordinary integral and $r$ its regular lift ratio.
Then the singular integral at the rational pair on $f$ must be $z$ times
the singular integral at the model shear on $t$.

Assume [ordinary germ transport](../GermTransport.md) $R$ with these
regular normalizations. `modelLabel` is the shear coordinate on the
localized component. By transport evaluation, on matching germs its
transported form on $f$ equals the invariant shear coordinate on $t$.
At $z=a/b$, `value_eq_iff` converts the singular comparison to equality
of the two basis evaluations. Every ambient test has a matching germ, so
`normalized_iff` identifies this condition with equality of the ambient
orbital basis form and the transported shear as linear forms. Conversely
that equality gives the comparison for every matching pair.

`normalized_unique` takes an ambient test with nonzero orbital coordinate
and a matching descendant test. The ambient lift ratio is nonzero, so
any valid comparison forces the descendant integral to be nonzero.
Cancelling it proves uniqueness of $z$. Existence of transport and
validity of the singular comparison are separate analytic inputs.
