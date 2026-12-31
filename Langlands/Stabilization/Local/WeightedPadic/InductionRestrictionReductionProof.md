# Restriction of polynomial traces, filtrations and levels

`TraceImage.inductionRestrictionReduction` proves
`TraceImage.InductionRestrictionReduction`. The argument assumes finite length,
unitarity for the twisted pair, and tempered constituents for each induced
section model as specified by the premise. It uses this premise through
`realizesWithModel`, both to recognize the traces of induced pairs and to
identify their vectors with sections.

Let $L$ be the chart from $M$ to $X$ and $I$ the map from distributions on
$M$ to distributions on $X$. Choose a full lattice for $M$ by `rationalHeights`.
By `inductionExtension` and `TraceOrbitReduction.traceAt_zero`, applying $I$
to the trace of any tempered pair on $M$ gives the trace of its induction
along $L$ at zero. The extension to reducible pairs is used here.

## Induction in stages

Fix a chart $Q$ from $N$ to $M$ and an inducing family for $Q$. A maximal split
torus of $X$ gives a semistandard compact by `semistandardCompact`. Its
factorization property lets `compositeSourceLevi` supply a single compatible
composite chart $P$ from $N$ to $X$. Choose its compact picture once by
`twistedInduction`, using the original lattice and the same pair on $N$.

At each parameter $s$ the premise realizes the inner induction as a tempered
pair on $M$ equipped with an `InnerModel`. The root identities from
`compositeRadical` give `StageNormalization.of_roots` with outer parameter zero
and both other parameters equal to $s$. Thus `twistedStages` gives an
equivalence respecting both ordinary actions and origin operators.
`twistedDistribution_eq_of_equivalent` identifies the distributions. Consequently
$I$ sends the inner family to the composite family pointwise at the same $s$.

A generator of `proper` for $M$ now maps to a generator of `below` for $X$
with the same inducing group $N$, dimension bound, and irreducible pair.
Linearity extends this to the span. For `Good`, evaluating the pulled back
form on the inner family gives exactly the polynomial on the composite family.
The composite chart and its picture are independent of $s$, so the original
`phaseSpan` applies without any change of variables.

## Levels

For a compact open subgroup $H$ of $X$, `Generation.uniformLevel` supplies one
compact open subgroup $K$ of $M$. Its inducing factor is trivial, and for
every compact-picture point $k$ and $m$ in $K$, the element $k^{-1}i_L(m)k$
lies in $H$. If a vector is fixed by $H$, right translation by this element
and the left covariance of sections show that the section value at $k$ is
fixed by $K$. For a generator of `blind` at $K$ each such value is zero.
`CompactInduction.extK` then makes the whole section zero. The induced pair
at zero therefore supplies a generator of `blind` at $H$, and the assertion
again extends by linearity to the span.
