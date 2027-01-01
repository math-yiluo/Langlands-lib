# Recovering the full transform from the imaginary trace image

`InducedSpectralImageStatement` is a criterion linking the imaginary values of the induced characters in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4, p. 433 to the spectral type projections of IV.3.4, pp. 461–463.

Take a rational twist on a group of rational points equipped with a real reductive group structure of inner type. Assume the twist is topological and fix a continuous unitary character and Haar measure. Use the inducing data, Weyl charts, block labels and center intertwiners of `RationalSpectralTransportStatement`. In particular, the normalized elliptic representatives index the block coordinates with the same size and parameter dimension in both descriptions.

There is a unique linear family $T$ of the actual imaginary induced characters on smooth compactly supported tests, in the sense of `LeviTraceData.IsTraceFamily`. For this family the following conditions are equivalent.

1. The image of $T$ consists exactly of the imaginary restrictions of Paley–Wiener families satisfying the chart equations `Compatible`.
2. There is a unique complex linear extension $\Phi$ into the full product of the block Paley–Wiener spaces, where extension means `onTwists` composed with $\Phi$ gives $T$. Every such extension has the same kernel as $T$ and satisfies `SpectralImage` for an action obtained from the rational chart formula. This means its range is the fixed space and the action on each evaluation belongs to the span of evaluations at joint eigendistributions of that ambient spectral type.

Here `onTwists` reverses the identification of Paley–Wiener data before restricting to the imaginary axes. The identity principle makes this map injective, so the axis image determines a linear lift and its kernel. The fixed-space criterion and transport of types come from `RationalSpectralTransportStatement`. This equivalence leaves the verification of the axis image and the identification of the orbital kernel separate.
