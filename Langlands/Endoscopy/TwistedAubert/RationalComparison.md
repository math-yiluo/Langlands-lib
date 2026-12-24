# Specialization of rational intertwining families

In the fixed-piece comparison of AGIKMS §4.3 (proof of Lemma 4.1.4, pp. 84–86), reordering the inducing data must respect the extra operator on the constituents. This module derives a criterion for such a comparison from rational families in the compact picture.

`CompactVariation.fixedValue` transports the value of an intertwining family to the models at parameter zero. `InverseAlong` requires both presentations to be regular with mutually inverse values on a punctured neighborhood along a curve. At these points the fixed numerators compose in either order to multiplication by the product of the two denominators.

`AnalyticComparison.of_scalar` factors a nonzero analytic scalar germ into a power of the variable and an analytic unit. Multiplying the backward family by the reciprocal unit leaves the forward family unchanged. Applied to the numerators along an analytic curve, this gives `CompactVariation.comparison` even when the denominators vanish at zero.

`CompactVariation.common` assumes that the two induced parameter curves are analytic at zero and specialize to zero. It also requires two families of extra operators analytic on vectors, intertwined by the forward value on the punctured neighborhood. The fixed numerator then intertwines those operators there, and it intertwines the analytic translations for each group element. Specialization gives common factors for the two representations with their extra operators at zero. The criterion leaves the construction of the inverse families and verification of the extra operator identity to the application.
