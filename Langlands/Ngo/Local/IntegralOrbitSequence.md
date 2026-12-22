# Integral inverse orbits on a product of discs

Write $R=K[[t]]$ and $F=K((t))$ for a field $K$. Take Springer data on
$R$, with affine group $G$, affine acted-on scheme $V$, reference point
$\gamma$, invariant $\chi$ with affine target, and a centralizer family from
$J$. Suppose the inverse translates $g_i^{-1}\gamma$ of the reference point by
a sequence of loops all extend to the disc.

`Langlands.GroupScheme.Loop.IntegralOrbitSequenceStatement` asserts the
existence of $x\in G(F^{\mathbb N})$ and $z\in V(R^{\mathbb N})$ with
$\chi(z)=\chi(\gamma)$ and $z|_{F^{\mathbb N}}=x^{-1}\gamma$. If left
translation of $x$ by some $J(F^{\mathbb N})$ point through the reference
homomorphism makes the value of every regular function on $G$ a sequence
with bounded pole orders, some sequence of centralizer loops makes the
original $g_i$ bounded in the same sense.

This is a step toward the truncation in Ngô §3.4. Affine schemes take ring
products to products of sets of points. In particular the product of the
Laurent fields permits arbitrarily large pole orders before translation.
The conclusion provides the bounds used in `BoundedLoopSequence`.
