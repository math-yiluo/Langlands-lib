# Proof of existence, uniqueness and local constancy of the decomposition

`splittingDecomposition` proves [SplittingDecompositionStatement](SplittingDecomposition.md). `ConjugatingIsoRoots.square` expresses each frame element as a transporter of embedded tori over the separable closure. Hence $h_X^{-1}h_Y$ normalizes the pinned torus. The Galois transporter lemma gives the same conclusion for $h_Y^{-1}\sigma(h_Y)$, using projection to the original scheme to compare the actions on points. Multiplying yields a normalizer point for the required difference.

`GroupScheme.weylGroup` identifies its action on the character lattice with a Weyl element $w$. The canonical representative $n(w)$ has this same action. Apply `SplitPinning.exists_torus_mul_of_weylAction_eq` to the two inverses. Inversion then puts the torus factor on the right, as required.

The [comparison of paths with equal translated endpoint](SplittingFormulaProof.md) gives a unique label. Cancelling the common section value and using the monomorphism of the pinned torus gives a unique torus coordinate. Finally the map $\sigma\mapsto\sigma(h_Y)$ is locally constant by `InnerFormGalois.isLocallyConstant_smul`. The same comparison proves local constancy of the label and of the corrected torus value.
