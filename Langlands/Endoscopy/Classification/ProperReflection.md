# Two lower principal transfers and a simultaneous flip

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 compares extended GL characters with connected packet values in ECR1 and products of connected packet values with the full distribution in ECR2. The following reduction uses both comparisons with their specified embeddings, together with the operator calculation of `ProperFlip` arising from §1.10.

## Overlap pairs

`OverlapPair` records a supported test, a matching ordered pair of connected tests and a principal preimage for each of those two tests. The factor keys, including the twists, come from the chosen ordered datum at the given representative. `product` multiplies the two extended GL character values. Under ECR1 at the two keys, `OverlapPair.value` identifies this product with the ordered value by transporting the principal comparisons along the parameter equalities. `exists_source` realizes every `OverlapTest` this way.

`OverlapGeometry` requires ordered cuts with `Geometry` and `KernelRows`, and a `ReferenceChart` with `Generated`. These conditions supply the matching equations, control the kernel of the ordered evaluation and give generation of supported tests by overlap tests. Suppose a linear form agrees with the GL product on all overlap pairs. Choose one such pair for each overlap test. Then `KernelRows.of_overlap` extends the equality to every finite matching sum, including an empty sum. This proves `OverlapGeometry.sum`.

Consequently, when the linear form computes a packet distribution on supported tests, ECR2 for that packet at this representative is equivalent to the GL comparison. In `OverlapGeometry.iff` necessity follows by evaluating each matching pair. Sufficiency applies the sum identity to one term.

## Simple sides

For a positive presentation $p$, `FlipTests` compares the GL product on every overlap pair with the normalized sum of simultaneous flip traces weighted by residual signs at the restriction of $s$ with its Arthur shift. This test uses no packet at the upper key. If `SimpleSides` holds, both ordered factor keys are strictly smaller. Under principal transfer at smaller keys, `OverlapGeometry` and `ProperModel` for $Q$, `ProperModel.flip_iff` specializes the equivalence using `ProperModel.flip`. This reduces the ordered comparison for $Q$ to the indicated equalities of traces. Their analytic verification is a separate hypothesis.
