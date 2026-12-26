# Proof of the product comparison on ordered cuts

`Langlands.Endoscopy.CoTempered.orderedProduct` proves
`OrderedProductStatement`. This is the internal reduction in `OrderedProduct`
for the paired-extension normalization and Levi comparison of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §1.10 and §6.3. The proof uses
the theorem `Langlands.Endoscopy.CoTempered.leviIndex` of the module
`LeviIndexProof`, which proves `LeviIndexStatement`.

## Linearity on the full test space

At each tuple of rational representatives the function on the quotient
obtained by twisted conjugation depends linearly on the test. Quotient
induction checks both linearity laws directly. For a pure tensor,
`piTwistedOrbitalIntegral` gives integrability from the individual
integrability hypotheses and the comparison of centralizer measures in
`LeviOrbitFamily`. The span theorem `SchwartzBruhat.span_piTensor` and
closure under addition and scalar multiplication extend this to every
test. Integral linearity and the finite weighted sum therefore give a
distribution whose value is exactly `productSum`.

## Reading the signed coordinates

Insert one GL variable at a time into the Levi and apply the lift of the
word flipping every entry without permuting them. Projection gives
continuity of the twist at each occurring label. By involutivity each
selected sign acts by a homeomorphism. Apply the block charts, flatten
the two indices to a dependent sum, change the signs after transport
along the label equalities, and reindex by `T.C.pos`. Evaluation at the
image of a position gives `Reads`.

For any chart with that property, reindex the product defining the GL
tensor by the same bijection. Each test is constant under its selected
twist. The resulting product over cycles and then positions is precisely
the tensor of `T.cycleTest`. On the target, the two inverse block charts
cancel. On the source, the signed lift fixes `(1, ε)` since it preserves
all unit entries and acts trivially on the residual variable. The
translation in `LeviIndex.original` thus cancels the inverse translation
in `LeviProduct.source`.

## Distributions and the normalization

Use pairs of a cycle index tuple and a residual regular orbit for both
the comparison indices and the evaluation functionals. Apply the residual
distribution in the second variable, pull back the first variable to cycle
coordinates and evaluate the product distribution. On the source first
apply `original`. The tensor formulas follow by `partialApplySnd_tensor`,
linearity and the chart identities above.

For a matching pair in these coordinates multiply the target test by
`LeviIndex.ratio`. Linearity gives exactly `OrderedProduct.Matches` on
the original source and scaled target. The last implication of `leviIndex`
now applies the assumed unshifted law to give the required shifted trace
on the tensor with the sum of residual tests.
