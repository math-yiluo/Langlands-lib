# Reduction to one centered segment over the reals

`SingleTranslation.realSingleSegmentInductionReduction` proves a conditional reduction of `DiscreteSeriesSegmentDiagramAtPointStatement`, the point assertions in Mœglin–Waldspurger, Lemma I.8(ii). It isolates the individual segment identification used in the translation argument of §I.7. The formulation is derived from `RealDiscreteSegmentLines` and the two-block instance of `RealFlagLine`.

The hypothesis `RealSingleSegmentInduction` concerns a unitary discrete series of $GL_2(\mathbb R)$ with parameter induced from a character of exponent $z$ and positive weight $w$. Write $r=k+1$ and $b=z+k/2$. For any centered segment quotient of length $r$, it asserts that its Harish-Chandra module is induced in degree $\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$ from a line with differential

$$ (b-w/2+1/2)\operatorname{tr}_0+(b+w/2-r+1/2)\operatorname{tr}_1. $$

Here the parabolic and Levi projection have the specified triangular and block diagonal descriptions for the paired flag of sizes $(r,r)$. The hypothesis quantifies over all such parabolics and lines. The differential is specified on the whole parabolic and includes the twist in the convention of `IsCohomologicallyInducedFromTwist`. The module does not prove this identification.

## Proof of the reduction

`segmentFlag` constructs the line at shift $m$ using `flagLine` and $2t=w$. In `segmentLine` the trace factors through the Levi by `realFlagLeviCharacter_projection`. Its values on the diagonal generators give the entries required by `RealPairedSegmentLine`. The hypothesis at $m=0$ gives the original induction.

For any requested lower bound on the shift, take $m$ equal to that bound. `realRaisedSegmentExistence` gives the discrete series and quotient for weight $w+2m$ and identifies the diagonal entries with the shifted ones. Apply the same hypothesis to this new segment. Tensoring the resulting line with the extremal coefficient gives a line by `realSegmentExtremalCoordinates` and the tensor unit isomorphism. Its differential is the sum of the two differentials by induction on tensors. The extremal summand contributes $m(\operatorname{tr}_0-\operatorname{tr}_1)$. Rewriting both half sums as filtered sums, `cancel_trace` verifies on each block that the resulting entries are the original ones. Apply the hypothesis to the original segment with this tensor line on the same parabolic in the same degree. This establishes `RealDiscreteSegmentLines`, so `realDiscreteSegmentLinesReduction` gives the conclusion.
