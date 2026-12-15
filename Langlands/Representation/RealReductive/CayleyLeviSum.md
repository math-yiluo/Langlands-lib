# The wall sum in compact Levi Cartan coordinates

Let $B$ be the compact Cartan algebra of the norm-one Levi, $A$ its
identification with the real root kernel and $J=T A$ its embedding in the
inverse Cayley Cartan. Assume the distinguished compact root $\beta$ has
coroot generator equal to the Cayley normal $N$.

For a compact Weyl index $j$, `wallLeviWeylMap` applies $j^{-1}$ to $JX$,
takes the first coordinate in `compactWallChart`, and transfers it back by
$A^{-1}$. Write $D_j$ for this endomorphism of $B$. For $j$ in
`wallNormalFiber`, the normal maps to $N$ or $-N$. By
`wallNormalFiber_kernel`, $\beta(j^{-1} JX)=0$. In the compact chart the
root evaluates as $2it$ in the normal coordinate $t$, so the projection
retains the entire vector. Thus $JD_j=j^{-1}J$ on $B$. Injectivity of $J$
and finite dimensionality make $D_j$ bijective.

`wallKernelSum_eq_levi` expresses the wall sum at $z$ as the sum over this
same fiber of `normalizedCompactCharacterTerm` at $D_j A^{-1}z$, with the
positive roots and parameter restricted to the Levi. This follows by the
intertwining equality and `wallKernelTerm_eq_levi` for each summand.
The argument uses only the linear wall chart and the transfer of individual
terms. It leaves the indexing set as a subset of the ambient compact Weyl
group.
