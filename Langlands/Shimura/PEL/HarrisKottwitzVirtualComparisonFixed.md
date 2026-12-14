# Frobenius fixes the comparison unit

`translatedAction` expresses right multiplication in the coordinates obtained using the norm conjugator, then returns to the original coordinates. For a rational element, if this right action corresponds in the frame to precomposition by a map commuting with Frobenius, then the translated action commutes with the twisted operator. The proof tests the two sides in the injective frame on the image of the surjective Frobenius. Tensor induction extends the result to all elements with Frobenius acting on coefficients.

`comparison_fixed` applies this computation when the translated action relates two pairings with the same one-step transformation law. Surjectivity of the twisted operator and cancellation of the common multiplier show that the coefficient transform gives the same pairing. Perfection and faithfulness of the right action then give equality of the two comparison elements.
