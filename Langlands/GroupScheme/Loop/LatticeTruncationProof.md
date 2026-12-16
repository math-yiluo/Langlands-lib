# The finite window correspondence

`Langlands.GroupScheme.Loop.latticeTruncation` proves `LatticeTruncationStatement`.
Write $D=A[[t]]^r$. Translation by a monomial realizes $t^d D$ for every
integer $d$. This shifted standard lattice consists precisely of columns
whose coefficients below $d$ vanish. The bounds are therefore the two
inclusions $t^N D\subseteq L\subseteq t^{-N}D$.

The window map takes the coefficients in degrees $-N$ through $N-1$.
On $t^{-N}D$ it is surjective by forming power series with the prescribed
coefficients and translating them by $-N$. Its kernel is $t^N D$ by the
coefficient calculation. In particular membership in a bounded submodule
is detected on the upper bound by membership of the window in its image.

The matrix `Lattice.shift` acts on the window by multiplication by $t$.
In positive index rows the matrix product reduces to one summand, and in
the first row the preceding coefficient vanishes by the upper bound.
Thus the truncation of any submodule satisfying the bounds is shift-stable.
Conversely the preimage of a shift-stable submodule inside the upper bound
is closed under multiplication by every series. `Lattice.stable_smul`
proves this by induction on the number of remaining degrees. If the column
belongs to $t^{N-m}D$ with $m>0$, multiplying by $t$ reduces $m$ by one.
Splitting off the constant coefficient of the series
therefore reduces the claim to the shift and scalar multiplication. At
$m=0$ the product is already in the kernel. The inverse image now gives
existence and the kernel calculation gives uniqueness.

For a coefficient map $A\to B$, the $B$-span of the image of the truncated
submodule is shift-stable by span induction. Its inverse image thus contains
the disc span of the original coefficient images. The opposite inclusion on
windows follows directly on generators. Preservation of the bounds uses
`Lattice.HasBounds.extend`.

Finally, a coordinate span is characterized by vanishing off its indexing
set, using the expansion in coordinate vectors. In the window at $N+1$
the last block corresponds to $t^N D$ and the span excluding the first block
to $t^{-N}D$. Applying surjectivity and detection of membership gives the
two required inclusions for the preceding bound.
