# From weighted coordinates to linear coefficient families

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §4.2.3, p. 58 and the proof of Lemma 4.7.2, p. 65, use
the same positive weights as the twisting line bundle varies. This module
connects two formulations of that decomposition. All constructions take a
proof of `WeightedTwistStatement` as an explicit input.

Given weighted coordinates `L` on the original scheme and a model `T` of
its twist by $D$, `L.presentation` chooses a linear structure with summands
$E_i\otimes D^{w_i}$ from the tensor formula. The accompanying
`presentation_compatible` extracts the agreement with `L` in every frame.

* A common finite étale splitting cover for the $E_i$ gives
  `HasSplitPresentation D T.bundle` by keeping the ranks and weights of `L`.
* For a curve over a field and a choice of twists for every $D$,
  `WeightedLinearization.isLinearCoefficientFamily` fixes those same modules,
  ranks and weights before invoking the presentation for each $D$. This is
  the input `IsLinearCoefficientFamily` of `JetInterpolation`.
* For the chosen scalar twists `twistedBundle`, unpacking the existence of
  weighted coordinates gives `HasWeightedLinearization.isLinearCoefficientFamily`.

The linear family conclusion uses local freeness alone for the coefficient
modules. Only the split presentation also requires the common splitting cover.
