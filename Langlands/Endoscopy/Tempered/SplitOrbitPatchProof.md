# Construction of the normalized principal orbit patches

`Langlands.Endoscopy.SplitBC.splitOrbitPatch` proves `SplitOrbitPatchStatement`, a local calculation for the regular nilpotent term in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3). Let $Y$ be the specified sum of negative simple root vectors with nonzero coefficients, and $H$ its stabilizer. The same measure $\nu$ on $H\backslash G$ works for square homogeneity and the small patch calculation. These conclusions apply to every distribution representing the orbital integral for $\nu$. Existence of such a distribution is a separate assertion.

## Dimension

The public lemma `Langlands.Endoscopy.SplitBC.PrincipalPatch.dimension` works over any field of characteristic zero. Write $J$ for the Gram matrix. In symplectic type $JX$ is symmetric, so its diagonal and strictly upper triangular coordinates determine $X$. In odd orthogonal type $JX$ is skew symmetric. Its diagonal vanishes in characteristic zero and its strictly upper triangular coordinates suffice. In each case the corresponding coordinate map on the Lie algebra is injective because $J$ is invertible. For a matrix of size $N$, let $k$ be the number of positions strictly above the diagonal. The two triangles and the diagonal give $2k+N=N^2$. Thus the upper bounds are $k+N$ for $N=2n$ and $k$ for $N=2n+1$, both equal to $n+2n^2$. The reverse inequality is `lieDimension`.

## Two normalizations

Apply `exponentialHaar` to choose $dg=a\mu$ matching the given additive Haar measure $dY$ on sufficiently small compact open sets, including after conjugation. Apply `splitStabilizerVolume` to obtain $dh_0$ with eventual volume $|t_j|_F^n$ on $H\cap e(t_jL)$. The subgroup $H$ is closed because the stabilizer condition is a matrix commutation equation. Local compactness and second countability give regular Haar measures.

Set $r=dY(L)>0$. Use `compatibleMeasureExists` on $r^{-1}dg$ and $dh_0$ to obtain $\nu$. Multiplying the two Haar measures by $r$ preserves compatibility because it multiplies each side of the integral formula by $r$ and preserves integrability of the quotient average. Thus $dg$ and $dh=r\,dh_0$ give the same quotient measure. This proves the stabilizer formula with factor $r$, and `splitOrbitScaling` gives the square homogeneity for every distribution representing the integral for $\nu$.

## Small patches

`splitCentralizer` gives the maximal nilpotence index of $Y$. Every conjugate of $Y$ is nilpotent, so `splitOrbitOpen` supplies a local section on the orbit. Apply `orbitPatchLift` with the assumed preimage condition on $\operatorname{ad}Y$. Eventually the points of this orbit in $Y+t_j B$ are exactly those obtained from $K_j=e(t_jL)$ by inverse conjugation.

Compactness of $L$ puts $t_jL$ eventually inside both the volume comparison neighborhood and the neighborhood of `exponentialFactor` for the zero projection. For $x\in t_jL$ the translation identity gives

$$
e(x)K_j=e(x+t_jL)=e(t_jL)=K_j.
$$

Since $e(0)=1$, this proves closure under products and inverses. The chart property makes $K_j$ compact and open. With $r^{-1}dg$ the volumes are the additive volumes of $t_jL$ for $r^{-1}dY$. This last measure gives $L$ volume one, so `StabilizerVolume.scaled` gives the power $|t_j|_F^{n+2n^2}$. Consequently the two measures in the `OrbitPatch` witness satisfy

$$
(r^{-1}dg)(K_j)=|t_j|_F^{n+2n^2},\qquad dh_0(H\cap K_j)=|t_j|_F^n.
$$

These are exactly the two powers required with stabilizer exponent $n$ and degree $2n^2$.
