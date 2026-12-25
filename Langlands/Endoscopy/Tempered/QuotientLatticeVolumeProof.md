# Proof of the quotient lattice volume identity

`Langlands.Endoscopy.Tempered.quotientLatticeVolume` proves
`QuotientLatticeVolumeStatement`, a measure comparison for
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.

Write $K=C^{-1}L$, let $H$ be its annihilator for $\psi\circ\gamma$ and
put $A(T)=(L+C(B))\cap R^{-1}T$. The subgroup $K$ is compact open since
$C$ is linear and injective. Compact open duality gives the same property
for $H$.

For $\alpha(z,y)=\gamma(Rz,Ry)+\omega(z,y)$, the right annihilator of
$A(K)$ is $A(H)$. Indeed, test against $Cb$ for $b\in K$ to get
$Ry\in H$. Testing against $z-C(Rz)$ for $z\in L$ gives
$\psi(\omega(z,y))=1$, hence $y\in L+C(B)$ by hypothesis. Conversely,
if $y\in A(H)$ and $z\in A(K)$, subtracting a suitable $Cb$ from $z$
puts it in $L$ and leaves $\omega(z,y)$ unchanged. The character is
trivial on this term and also on $\gamma(Rz,Ry)$.

`dualLatticeVolume` therefore gives $c_\beta(\mu)=|D|_F\mu(A(K))\mu(A(H))$.
Multiplying by $\nu(K)^2$ and applying `latticeFiberVolume` for $T=K,H$
gives $|D|_F\mu(L)^2\nu(K)\nu(H)$. The last two factors give
$c_\gamma(\nu)$ by `DualLatticeVolume.fourierConstant`.
