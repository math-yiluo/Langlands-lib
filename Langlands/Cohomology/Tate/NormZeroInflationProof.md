# Inflation of norm-zero tensor cocycles

`Langlands.Tate.inflateNormZero` proves `InflateNormZeroStatement` by
specializing the fiber sum formula `TorusClass.Tower.cochain_change`
in `Langlands.Stabilization.TwistedElliptic.PairTateFiber`.

Write $\pi:G\to H$ for the finite surjection, $\iota:A_H\to A_G$
for the map of coefficients and $\tau:D_H\to D_G$ for the lattice
identification. The integers $n$ and $|\ker\pi|$ are equal since
multiplying either one by $|H|$ gives $|G|$. The elementary identity
`NormZeroInflation.sum_comp_fibre` also records how summation of a
function pulled back along $\pi$ counts each fiber with this multiplicity.

Put $e(h,t)=\iota(a_H(h,t))$. Intertwining the actions by $\iota$
transports the cocycle identity to
$$
g e(\pi k,h)-e(\pi(gk),h)+e(\pi g,\pi k\,h)=e(\pi g,\pi k).
$$
Writing $b=-\beta$ in the assumed inflation relation gives
$$
|\ker\pi|\,a_G(g,k)+b(gk)=b(g)+g b(k)+e(\pi g,\pi k).
$$
For $X(h)=\tau(hx)$ we have $g\tau(x)=X(\pi g)$ by equivariance.
The Tate class hypothesis on $a_G$ supplies the vanishing of
$H^1(\ker\pi,A_G)$ used in the fiber sum formula. This part of the
Tate hypothesis alone suffices for the argument.

Let $z_G$ and $z_H$ denote the norm-zero cochains for $(a_G,\tau x)$
and $(a_H,x)$. The formula provides one $w\in A_G\otimes D_G$ with
$$
z_G(g)+w=b(g)\otimes\sum_{h\in H} X(h)+gw+
  \sum_{h\in H} e(\pi g,h)\otimes X(\pi g\,h).
$$
The first term on the right vanishes since $\sum_h X(h)=\tau(\sum_h hx)=0$.
The last sum equals $(\iota\otimes\tau)z_H(\pi g)$ by linearity.
Hence the transported lower cochain minus the upper one is $g(-w)-(-w)$.
Taking $v=-w$ gives the claimed sign and the unscaled comparison.
