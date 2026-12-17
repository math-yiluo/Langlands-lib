# Adjusted Aubert duality on a two-block constituent

This auxiliary calculation prepares the left block test in the ordinary support argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3), Appendix C.3. The issue is the sign in passing from the alternating sum of Aubert to the adjusted involution on a normalized Jacquet module.

For positive $a,b$, `cutTensor` transports the virtual external tensor map along the equality of the binary block shape with the explicit shape of `Shahidi.twoBlocks`. Its object formula follows by checking the families at indices zero and one. The alternating sum on this Levi acts factor by factor. The proof uses `binaryAlternatingTensor` and `supportSign_card` from `AdjustedHomogeneousMultiplicativityProof`, with the shape transport applied to the former.

Suppose $X\boxtimes Y$ occurs in the normalized Jacquet module of irreducible $Z$, with irreducible factors. The size of the supercuspidal support of $Z$ is the sum of the sizes for $X,Y$ by `CutPair.support`. The exponent for the ambient sign, rank minus support size, therefore splits as a sum. `CutPair.adjusted` concludes that multiplying the Levi alternating sum on this tensor by the ambient sign gives the tensor of the two adjusted classes.

`adjusted_same_support` proves that the adjusted image of an irreducible admissible representation of positive rank is the class of an irreducible admissible representation with the same supercuspidal support. Existence of the irreducible image follows from `LanglandsHeadDuality.adjustedOperator_irreducible_eq`. If its support differed, its multiplicity in every summand of the alternating sum would vanish by `support_induce_jacquet`, contradicting its multiplicity one in its own class.
