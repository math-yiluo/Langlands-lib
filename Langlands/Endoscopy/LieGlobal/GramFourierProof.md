# Fourier inversion for the measure in Gram coordinates

`Langlands.Endoscopy.LieGlobal.padicGramFourier` proves `GramFourierStatement`.
Write $e(x,y)=\psi(xBy^t)$ and $d=|\det B|_F$. Symmetry and
nonsingularity of $B$ give a self-dual bicharacter. With product measure,
`Matrix.dotProduct_mulVec` identifies its transform at $x$ with the row
transform evaluated at $xB$.

Scale product measure by $\sqrt d$, a strictly positive factor. To identify
it by `eq_selfDualMeasure_iff`, apply the scaled transform twice to a
Schwartz–Bruhat function. Pull out both square roots. The inner transform
is a row transform composed with right multiplication by $B$. The change
of variables `rowFourierIntegral_vecMul`, with scalar modulus supplied by
`padicScalarHaarScaling`, therefore introduces $d^{-1}$ and changes the
frequency to $xB(B^{-1})^t=x$. The equality uses the transpose of
$B^{-1}B=1$ and the symmetry of $B$. Now `rowFourierCompatibility` gives
the original function at $-x$ and the three factors multiply to one.
Applying `bicharacterFourier_smul_measure` once gives the asserted formula
for the transform itself.
