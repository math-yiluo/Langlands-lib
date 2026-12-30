# Geometric transfer on the inner fibre

MW, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.5, pp. 333–335 compares transfer for a twisted space of inner type and for its realization as a fibre in a larger group. `FibreTransferStatement` gives the transfer diagram of p. 335 for a fixed pair of auxiliary charts over a non-archimedean local field of characteristic zero.

Let \(A\) be the source inclusion and \(B\) the auxiliary inclusion. Assume the measure and orbit hypotheses of `CompactInclusion` and `AuxiliaryFibre`, the geometric chart comparison `NormFibre`, and the root and cycle comparison `FibreFactors`. Both source twists must be geometrically inner. In particular the ambient twist may be the identity. Both moving determinants are then one.

There is a restriction \(r\) on stable quotients preserving the evaluations at corresponding auxiliary points, and a scalar \(c\in\mathbb C^\times\) such that
\[
 c\, T(\operatorname{res} v) = r(Uv)
\]
for every smaller transfer \(T\) and ambient transfer \(U\) in the given normalizations. The source restriction exists, and the equality holds for every such restriction along \(A\). With the choice of absolute normalization in MW, agreement at one common pair if any exist suffices for \(c=1\). The same \(r\) works for all transfers. This assertion uses the compact invariant and stable quotients in the chosen measures. Comparison between different auxiliary charts requires additional transition data.
