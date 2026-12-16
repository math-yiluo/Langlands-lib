# Twisted cohomology of a compact real torus

This is an explicit calculation for the geometric invariant in real twisted endoscopy. It uses the pairs and conjugation action of Kaletha, §4.3, pp. 20–21, with the convention of the left side of (4.4.1), §4.4 (`kaletha-disconnected-2210-02519-v2`). In (4.10.1) the image of this class contributes to the absolute transfer factor. The coordinate model is the product of norm-one tori with the involution used in `RealEllipticCharacterStatement`.

## The quotient

Write $T(\mathbb C)=(\mathbb C^\times)^{m+1}$. The first $m$ coordinates are indexed by `some i`, the last by `none`. Complex conjugation on the torus is $\sigma(x)=\bar x^{-1}$ in each coordinate. Thus $T(\mathbb R)=(S^1)^{m+1}$. The automorphism $\theta$ inverts the last coordinate and fixes the others. These are the maps `sigma` and `theta` of `EllipticCohomology`. While complex points have the same coordinate type as `EllipticDual`, the real structure here includes complex conjugation of the entries.

A Galois cocycle is determined by its value $z$ at the nonidentity element. In these coordinates `cycles` consists of pairs $(z,\delta)$ subject to
$$
z\sigma(z)=1,\qquad \theta(z)\delta=z\sigma(\delta).
$$
`H1` is the group quotient by the image of `boundary`,
$$
g\longmapsto \left(g/\sigma(g),\ g/\theta(g)\right).
$$
Multiplication by such a pair is exactly the change of representative by $g$ in §4.3. The map to the two-term complex convention in (4.4.1) replaces $z$ by $z^{-1}$. It preserves the neutral class.

## Statement

`RealEllipticCohomologyStatement` asserts that for every $m$ the homomorphism `comparison`
$$
\{\pm1\}^{m+1}\times(S^1)^m\longrightarrow H^1_\theta,\qquad (s,u)\longmapsto [(s,(u,1))]
$$
is bijective. This coordinate description is derived from the displayed equations. A boundary changes the cocycle coordinates by positive real factors $g_i\bar g_i$ and changes only the last coordinate of $\delta$, by a square. At the last coordinate the equations give $z_i^2=\delta_i\bar\delta_i$, tying the sizes of the two coordinates together.

## Results proved in the module

The involution $\sigma$ commutes with $\theta$. The equations are closed under multiplication and inversion, and these involution identities verify the boundary formula. `classOf_eq` characterizes equality of classes by their quotient being a boundary. Real circle points are fixed by $\sigma$ since complex conjugation inverts them. Signs are fixed by both maps and square to one. Thus `representative` inserts the signs and an arbitrary real point as a pair.

`class_representative` removes the last circle coordinate by choosing a circle square root there and setting the other coordinates to one. Such a change leaves the cocycle fixed. For the geometric class `geometric` with trivial pure twist, `geometric_eq_iff` proves that equality of two classes is exactly real twisted conjugacy. A boundary leaves the first $m$ point coordinates unchanged, and equality there suffices by taking a circle square root of the last-coordinate ratio in the conjugation formula $x^{-1}t\theta(x)$.

In the compact binary case $m=0$ no point coordinates remain after this reduction. `geometric_binary` gives the neutral class, so `pair_binary` gives one under every monoid homomorphism out of the quotient. This proves the evaluation for a pairing multiplicative in this variable. The construction of the general cohomological pairing is separate.
