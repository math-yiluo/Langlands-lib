# A square root for the change of form

The proof of `isometrySection` adapts the square root argument in
`Langlands.Endoscopy.Tempered.SplitOrbitOpenProof` to a continuous
involution reversing products and an arbitrary finite matrix index.
The intertwiner $P$ from `longStringSection` satisfies $YP=PX$ for the
nearby matrices of interest and tends to the identity. Put

$$D=b^{-1}\sigma(P)bP.$$

The sign condition on $b$ gives $\sigma(D)b=bD$. The skew equations on
$X,Y$ and the intertwining relation give $DX=XD$.

The squaring map on the matrix algebra, with the operator norm, has
strict derivative twice the identity at $1$. This is invertible in
characteristic zero, so the inverse function theorem over the complete
field gives a unique local square root $W$ of $D$ near $1$. Conjugating
$\sigma(W)$ by $b^{-1}$ gives a second such root, hence
$\sigma(W)b=bW$. Likewise conjugation by the unit $1+X$ fixes $W$, so
$W$ commutes with $X$. Both uses of uniqueness hold after shrinking the
neighborhood by continuity.

The product $PW^{-1}$ is therefore an isometry intertwining $X$ and $Y$:

$$\sigma(PW^{-1})\,b\,PW^{-1}=\sigma(W)^{-1}\,bW^2\,W^{-1}=b,\qquad
YPW^{-1}=PXW^{-1}=PW^{-1}X.$$

The proof uses `BaseChange.finiteAlgebra_exists_tendsto_unit` for the
square root and the corrected product to obtain maps into the units
tending to $1$.
