# Counting the kernel on fixed centres

`leviCoefficient` proves
[`LeviCoefficientStatement`](LeviCoefficient.md), the corollary of
Mœglin–Waldspurger X.4.1, printed p. 1175. Write all groups in the ambient
matrix realization, transporting the Levi groups by $\iota$. Set

$$
\begin{aligned}
C &= Z(\widehat G)^{\Gamma_F,\widehat\theta}, &
H &= Z(\widehat G')^{\Gamma_F},\\
F &= Z(\widehat M)^{\Gamma_F}, &
P &= Z(\widehat M')^{\Gamma_F},\\
X &= Z(\widehat M)^{\Gamma_F,\widehat\theta}, &
T &= X^0 .
\end{aligned}
$$

Here the notation $T$ means the image of the component taken **in the
Levi realization**. Likewise $P^0$ below means the image of the component
there. This convention needs only continuity and injectivity of $\iota$.

## From the pinning to the matrices

`coordinates` uses the fixed-centre decomposition
[`leviCenterProduct`](../../../Endoscopy/Weighted/LeviCenterProductProof.md)
in the torus of each pinning. The connected component maps into the
connected component of the image by continuity. Consequently
$C\le X$, $H\le P$, and every element of $X$ or $P$ can be written in
$C T$ or $H P^0$, respectively. The same coordinates give finite index
of the neutral subgroup in each ambient fixed centre. Indeed, the torus
subgroup is cut out by integral character equations, so
[`dualNeutralAnnihilator`](../../../Endoscopy/Weighted/DualNeutralAnnihilatorProof.md)
gives finite index before taking the image. Pulling back the neutral
subgroup of the image gives a subgroup containing that torus component.

## Intersections with the connected Levi centre

On the dual centre, commuting with the endoscopic element $s\widehat\theta$
is equivalent to commuting with $\widehat\theta$, since $s$ belongs to
the dual group. It follows that $Z(\widehat G)^{\Gamma_F}\cap H=C\cap H$
and $F\cap P\le X$. Also $T\le P$ because it is connected through the
identity in the centralizer of the Levi endoscopic element and centralizes
the Levi extension. In the opposite direction, ellipticity puts the
connected fixed endoscopic centre in the ambient dual centre. It commutes
with a lift of each $w$ in the endoscopic extension, hence with all
lifts, since two lifts differ by a dual group element. This gives
$P^0\le F$ and the corresponding inclusion for the ambient pair.

By compatibility of the endoscopic extensions, elements of $T$ belong
to $\widehat G'$ and centralize a lift of each $w$ there. Thus
$A=Z(\widehat G)\cap T$ lies in $Z(\widehat G')$. The same argument
with lifts gives $A=C\cap T$ and $B=Z(\widehat G')\cap T=H\cap T$.
Also $C\cap P\le H$, since elements in this intersection belong to
$\widehat G'$ and commute with its extension.

## Two counts of cosets

`relIndex_representatives` makes the natural injection of left coset
spaces a bijection when the smaller subgroup meets every coset. Apply
it first to $H\le P$. Since $P=H P^0$ and $P^0\le F$,
$[H:H\cap F]=[P:P\cap F]$.

Next put $K=F\cap H$. For $k\in K$ write $k^{-1}=zt$ with $z\in C$
and $t\in T$, using $K\le X$. Then $z\in C\cap P\le H$, so $t\in H$.
The element $t^{-1}\in B$ represents the coset of $k$ modulo $C\cap K$.
The second application gives $[K:C\cap K]=[B:A]$. Multiplicativity along
$C\cap H\le K\le H$ therefore yields

$$
b(G,G')=[H:C\cap H]=[B:A]\,[P:P\cap F]=[B:A]\,b(M,M').
$$

Ellipticity and the finite component index of $H$ make the left side
nonzero in the `relIndex` convention. Both factors on the right are
therefore nonzero, so the ratio defining `iLevi` reduces to $[B:A]^{-1}$.
