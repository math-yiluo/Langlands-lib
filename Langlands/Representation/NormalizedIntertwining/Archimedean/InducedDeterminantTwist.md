# Determinant twists of normalized block inductions

For blocks $\pi$ and complex exponents $t$, multiplication by $|\det g|_F^s$
identifies the compact-finite spaces of $I(\pi,t)$ and $I(\pi,t+s)$, where
$s$ is real and is added to every exponent. The compact action is unchanged
under this identification. The Lie action acquires the derivative of the
same determinant character as a twist on the ambient general linear group.

The proof applies `GeneralLinear.determinant_blockParabolic` to the embedded
Levi to obtain a product of block determinants. Its absolute-value power
cancels the extra character in the shifted normalized slice, leaving a
scalar multiple of the original slice. The determinant character is one on
the unipotent radical. Induction on the word of right derivatives verifies
membership in the shifted induction using the derivative product rule.
Twisting by $-s$ gives the inverse. The compact and Lie action formulas
follow from `determinantTwistKFinite_rep` and `determinantTwistKFinite_lie`.
