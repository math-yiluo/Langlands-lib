# Rational Levi realization of a matrix commutant

`Langlands.Endoscopy.MW.matrixLevi` proves `MatrixLeviStatement`.
Write $C$ for the subgroup of the matrix extension $L$ whose matrix
coordinates commute with every value of the cocharacter $i$.

Surjectivity of $C\to W$ gives a centralizing lift of each $w\in W$.
With the density of $q$, `matrixDominant` therefore gives a closed
realization $R$ of the ambient dual group and a dominant, star-fixed
weight $x$ whose dual cocharacter maps to $i$ under $R$.
The rational splitting identifies the ordinary Galois action with the
star action, giving the rational chamber required by `pinnedLevi`.
That theorem supplies a dominant, star-fixed cocharacter $\nu$ on the
original side with
$$
\langle x,\alpha^\vee\rangle=0 \quad\Longleftrightarrow\quad
\langle\alpha,\nu\rangle=0
$$
for every root $\alpha$. It also gives the rational parabolic, its
quasi-split Levi $M$ with a rational splitting, and the standard face
$f$ for this inclusion. The Levi space has identity twist and origin $1$.

The equality of vanishing sets lets `dualFace` identify the canonical
dual of $M$ with the full centralizer of the dual cocharacter of $x$.
Its closed embedding $j$ acts on dual torus points by precomposition
with the inverse of the cocharacter map of $f$. Set $S=R\circ j$.
Substituting the formula for $i$ and the image of $R$ into the range
equality of `dualFaceAction` gives
$$
 S(\widehat M(\mathbb C))
 = L.\mathrm{dual}\cap Z_{\mathrm{GL}_n(\mathbb C)}(i(\mathbb C^\times))
 = \{g\mid (g,1)\in C\}.
$$
Since the dual Levi is smooth, connected and affine,
`isConnected_range_rationalMatrix` shows that this kernel is connected
in the classical topology. Thus $C$ defines a `MatrixLGroup`.

For each $w$ take a lift $(g,w)$ implementing the ambient pinned action.
By invariance of $x$, `dualFaceAction` gives $(g,w)\in C$ and a point
$y\in\widehat M(\mathbb C)$ such that $S(y)g$ implements the Levi's
pinned action. The displayed equality puts $(S(y),1)$ in $C$, so the
corrected lift remains in $C$ over $w$. Finally `matrixPinning` applied
to $R$ and $S$ gives the dual group data for both extensions with these
same torus maps.
