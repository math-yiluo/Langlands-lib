# Smooth inverse coefficients from a unit finite vector

Let $P$ have a central character and be unitary on the Harris norm-one
group $G_1$. The theorem `harrisNormOneSmoothFiniteVector` constructs a
unit $K_\infty$-finite vector $v$ for which every inverse coefficient
$g\mapsto\langle y,P(g^{-1})v\rangle$ is smooth on $G_1$. Smoothness is
expressed by local extensions in real-algebra coordinates.

Start with a nonzero $K_\infty$-finite vector $x$. The real part of
$\langle x,P(g)x\rangle$ is positive near the identity. Apply
`harrisNormOneConjugationBump` there to obtain a nonnegative ambient
smooth bump $\phi$ whose pullback under the matrix realization $p$ has
compact support. The real part of the pairing of $x$ with its smoothed
image $Tx=\int_{G_1}\phi(p(g))P(g)x\,dg$ is strictly positive by the
value at the identity and positivity of Haar measure on open sets.

Two-sided Haar invariance and invariance of $\phi\circ p$ under normalized
$K_\infty$-conjugation make the smoothing operator $T$ commute with the
normalized action. The positive central scalar in each $K_\infty$ element
acts by the central character, so $T$ is an intertwiner for $K_\infty$.
Its nonzero image $Tx$ is therefore $K_\infty$-finite. By linearity, the
normalization of $Tx$ is also the image under $T$ of a scalar multiple of
$x$. The theorem `harrisNormOneSmoothedCoefficient` gives the asserted
smoothness for every $y$.
