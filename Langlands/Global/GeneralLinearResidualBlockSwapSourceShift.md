# The shifted diagonal Gram formula for equal blocks

`exists_blockSwapSourceGram_shift` treats a two-block section with equal block ranks. It assumes unitary central characters, the indicated automorphy data, cuspidality and split equivariance of the section, the line pole profile and the right quotient continuation. The conclusion gives a common right-contour threshold and a scalar Gram shift. For every smooth compact height profile and sufficiently far right shift, the diagonal product on the norm-one quotient is integrable. Its integral is a finite sum of imaginary-axis integrals plus the possible swap residue, with a common nonzero normalization. Both factors in every weight use the original profile.

## Derivation

Equality of ranks identifies the target shape of the swap with the source shape. This allows `exists_blockSwapSourceGram` to provide the unshifted diagonal expansion with exactly the Levi matching data required by `blockSwapGramWeylSum_shift`. The inducing section on the target is the source section. Use the larger of the initial threshold, the scalar contour threshold and the threshold for interchanging the compact group and contour integrals.

The unshifted formula rescales the target profile to $y\mapsto f(ay)$ for a fixed nonzero real $a$. The Laplace scaling formula replaces each target direction $D_w$ by `blockSwapRescaledDirection`, namely $a^{-1}D_w$, and multiplies the weight by $|a^{-1}|$. This real factor passes unchanged through conjugation in both the axis terms and the residue. Absorbing it into the common positive normalization gives the stated formula. The conclusion allows the numerator at one to vanish.
