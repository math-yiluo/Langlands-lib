# Recovering the base fiber for Jacquet selection

`mixedHeadSelection` proves [MixedHeadSelectionStatement](MixedHeadSelection.md).
The proof constructs both standard comparisons and uses the residual one to
build the input for Jacquet selection in case (4c). The ambient comparison
remains available for induction. The conclusion stops before the choice of an
individual packet member.

## The comparisons at the two ranks

Apply [MixedHeadInductionStatement](MixedHeadInduction.md) first to `U.base`
with `L.base`, then to `U.ext` with `L.ext`. Each application uses the same
descent, transfer and kernel hypotheses, together with the row's map laws and
the presentations, temperedness and ECR2 at its two tempered keys. These keys
are `x` and `p.residual` for the first row and `z` and `e` for the second.
Each comparison comes with `Maps.Records` identifying its coordinates. In
particular, the residual erasure preserves the old generators and kills the
new mixed generator.

## The base parameter with multiplicities

Write $X$ for the parameter at `x` and $Y$ for the one at `P.q.residual`.
The placement `U.base.P` identifies the good occurrences of $Y$ with those of
$X$ plus one, and its `total` identity gives the same increment for all blocks.
By `Catalog.expand`, the full count for $X$ is the number of good occurrences
plus twice the cardinality of `X.bad`. Since `P.pure'` gives `Y.bad = 0`,
subtracting the two counts gives `X.bad = 0`. This is `MixedHead.pure`.

The same `total` identity and `P.inducing'` express the blocks of $Y$ in two
ways. Both append the same mixed block. Cancel its singleton and expand $X$
using `X.bad = 0`. The resulting multiset identity equates the blocks of the
good occurrences of $X$ with the images of the tempered base blocks $(w,d)$
under $(w,d) \mapsto \mathtt{names.block}(w,d,1)$.

`MixedHead.labels` uses this identity twice. First, every occurrence has a
preimage $(w,d)$ and `L.label` gives its label as $(w,d)$ with the positive
length viewed as a natural number. Equal labels therefore give equal preimages
and hence equal catalog blocks. This proves `Fiber.reads`. Second, decode each
catalog block in the image by the label of any occurrence carrying it. For
every base block, `L.label` prescribes the value of this decoder on its image,
independently of the occurrence chosen. Mapping the decoder over the multiset
identity gives exactly `natBlocks` of the base, retaining every repetition.
Its default value outside the image is immaterial, even for an empty base.

## The selection diagrams

`MixedPlane.notBinary` at `P.q.residual` uses the standard range, presentation,
binary temperedness and the degree bound `sys.binary` to exclude
`AbelianIndexTwo` there. Rewrite `P.change₀` using `P.group₀` and compose with
the given rank change to `x.G`. The composite stays in the original family
and changes the degree by an even number, proving `Within`.

These facts and the two comparisons give `D : MixedHead.Choices L`.
`D.diagrams` uses the residual erasure formulas, the recovered fiber and
labels, and the supplied Aubert comparison and standard character agreement.
Apply the second conclusion of
[MixedComponentSelectionTableStatement](MixedComponentSelectionTable.md)
with the boundedness and projection hypotheses, the system, case (4c) and the
segment at the assigned occurrence. This yields `Nonempty (Result A D.diagrams)`.
Its `Result.input` uses that same residual comparison and the positive
operator restricted on the input side to the specified family and degree parity.
