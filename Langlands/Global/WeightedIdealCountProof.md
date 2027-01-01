# Proof of the weighted ideal count

`Langlands.Global.IdealCount.weightedIdealCount` proves
`WeightedIdealCountStatement`. The letters \(C_K,D_K\) denote `count` and
`density` as in `Langlands.Global.WeightedIdealCount`.

## Uniform estimate

Fix a number field \(K\) of degree \(d\) and a nonzero fractional ideal
\(I\). Write \(N=N(I)\) and \(b=N^{1/d}\). For nonzero \(y\in I\),
the ideal \((y)I^{-1}\) is integral. Thus \(|N_{K/\mathbb Q}y|\) equals
\(N\) times a positive integer. The product of the archimedean absolute
values with their multiplicities is at most the \(d\)-th power of the
supremum norm, so the embedded point has norm at least \(b\). Applying
this to differences gives separation by \(b\) in the ideal lattice.

For \(x>0\) and \(r<1\), the points counted in \(xB_K(r)\) are nonzero
and have norm at most \(2x\). There are finitely many by discreteness and
closedness of the lattice. If there are any, then \(b\le 2x\), and the
closed balls of radius \(b/3\) about them are disjoint and contained in
the ball of radius \(3x\) about zero. Comparing Haar volumes gives
\(\#(xB_K(r)\cap I)b^d\le(9x)^d\). Hence `count_le` gives
\(C_K(I,r,x)\le 9^d/N\), also valid for the empty intersection.

## Fixed ideal limit

We pull the lattice and the window back to the Euclidean mixed space by
`euclidean.toMixed`, a measure preserving continuous linear equivalence.
The window is compact and its boundary has zero volume by the sphere
formula. The integer dilation limit now follows from
`ZLattice.covolume.tendsto_card_div_pow'`. Multiplication by the dilation
after the equivalence identifies the points of the inverse-scaled lattice
in that theorem with our original lattice points in the dilated window.
`ZLattice.covolume_comap` and `mixedEmbedding.covolume_idealLattice`
identify the limit with \(D_K(r)/N\), including the factor
\(2^{-r_2(K)}\) in the covolume.

For positive real \(x\), put \(m=\lfloor x\rfloor\). The integer count
at scale \(m\) divided by \(x^d\) still has the same limit, since
\(m/x\to1\). For any \(s<r<t\) with \(r>0\), eventually

\[
 m B_K(s)\subseteq xB_K(r)\subseteq mB_K(t).
\]

Indeed the displacement of the two centers is \(|m-x|\), negligible
after division by \(x\). In `tendsto_count` we compare the resulting
counts with any strict lower and upper bound on \(D_K(r)/N\), choosing
\(s,t\) close enough to \(r\) by continuity of the ball volume.

## Signed weights

For each tuple of ideals the finite product of counts converges by the
fixed ideal limit. All scales are eventually positive simultaneously
because there are only finitely many coordinates. The uniform estimate
above bounds the absolute weighted product by the absolute value of
\(c_a\prod_i N(I_{ai})^{-1}\) times \(\prod_i9^{[K_i:\mathbb Q]}\).
The assumed summability therefore permits passage through the sum by
`tendsto_tsum_of_dominated_convergence`. Factoring out the product of the
archimedean densities gives the claimed limit.
