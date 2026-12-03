# Rational points of smooth group schemes as analytic Lie groups

Let `K` be a complete nontrivially normed field and `G` a group scheme over
`Spec K` whose structure morphism is smooth of relative dimension `n`.

`Langlands.GroupScheme.smoothPointLieGroup G hG` proves that the actual group
`rationalPoints G` of identity-test points, with the atlas
`smoothSchemePointCharts hG` and its scheme-chart topology, is an analytic Lie
group `LieGroup 𝓘(K, Fin n → K) ω`. For the induced group law on points,
`p * q` is the pairing of `p` and `q` followed by the
multiplication morphism, and `p⁻¹` is `p` followed by the inversion morphism
(Mathlib's `Hom.mul_def` and `Hom.inv_def`, both definitional). Multiplication
is therefore the analytic pairing `contMDiff_rationalPointPair` followed by
the analytic postcomposition `contMDiff_rationalSchemePointsMap` for the
multiplication morphism `X ⊗ X ⟶ X`, and inversion is postcomposition with the
inversion morphism.

`contMDiff_rationalPointsMap` records that a homomorphism of group schemes
between smooth group schemes induces an analytic map on rational points.

This construction uses the analytic structure on points of smooth schemes
from `SmoothSchemePoints` and the analytic pairing of `SmoothSchemeProducts`.
