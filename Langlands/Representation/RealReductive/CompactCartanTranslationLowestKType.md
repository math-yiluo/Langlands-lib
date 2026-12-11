# The lowest compact highest weight under singular translation

For a dominant, analytically integral shifted parameter \(\lambda\) that is nondegenerate on the compact simple walls, put
\[
\Lambda=\lambda+\rho_\Delta-2\rho_{\Delta_{\mathrm c}},
\]
where \(\Delta_{\mathrm c}\) consists of the compact positive roots. This weight is dominant for the compact positive roots and analytically integral. For a connected group, `exists_finiteDimensional_compactCartanHighestWeightModule` realizes it in a finite-dimensional module of the complex compact Lie algebra.

The corresponding bottom weight for the seed parameter \(\lambda+2\rho_\Delta\) is \(\Lambda+2\rho_\Delta\). If the seed contains that weight with multiplicity one and the finite-dimensional factor has its bottom line at \(-2\rho_\Delta\) with all weights shifted from it by sums of positive roots, compact tensor occurrence gives a nonzero highest vector at \(\Lambda\) in the full tensor. Its highest weight space is `compactCartanBottomTensorHighestWeightSpace`.

Under the Casimir hypotheses of `bottomHighestWeightSpace_le_compactCartanTranslationSpace`, including the positive-root-shift condition on the central spectrum, this space lies in the joint generalized eigenspace at \(\lambda\). The bottom tensor coordinate bound then gives multiplicity one, and every compact highest weight of this generalized eigenspace differs from \(\Lambda\) by a sum of positive roots.
