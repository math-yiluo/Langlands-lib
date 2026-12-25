# Proof of the fiber volume comparison

`Langlands.Endoscopy.Tempered.latticeFiberVolume` proves
`LatticeFiberVolumeStatement` by Tonelli's theorem. This calculation
supplies the change of lattice for the regular nilpotent comparison in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.

Keep the notation $A=(L+C(B))\cap R^{-1}T$ and $K=C^{-1}L$.
The sum $L+C(B)$ contains a neighborhood of zero and is open. Hence
$A$ is open by continuity of $R$. Since $RC=1$, $A$ is the image of
$L\times T$ under $(y,t)\mapsto y+C(t-Ry)$ and is compact.

Integrate the function
$$
 (x,b)\longmapsto 1_T(Rx)1_L(x-Cb)
$$
against $\mu\times\nu$. For $x\in A$, the allowed values of $b$ form a
translate of $K$. Off $A$ the integrand vanishes. This gives
$\mu(A)\nu(K)$. In the opposite order of integration, substitute
$x=y+Cb$ for each fixed $b$. The new integrand is $1_T(Ry+b)1_L(y)$.
Switching the order back and using translation invariance of $\nu$ gives
$\mu(L)\nu(T)$. The proof takes real values of this equality of extended
nonnegative integrals.
