# Infinitesimal characters of a Levi in ambient coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428 describes infinitesimal characters by Weyl orbits. In IV.3.4, pp. 461 and 463 the passage from the Weyl group of a Levi to the ambient Weyl group is used to label the elliptic coordinates and to control the rows of transfer. `SpectralCartanStatement` gives the underlying ordinary orbit comparison in the Lie algebra formulation of the Harish-Chandra parameter.

Let $H$ be a split Cartan of a finite dimensional complex Lie algebra $L$. A `SpectralCartan` includes the split Cartan hypothesis and a real linear map $c:M\to H$ whose image spans $H$ over $\mathbb C$. The ambient real root pairing $P$ on $M,N$ uses the cocharacter convention. Each normalized coroot $h=[e,f]$ for an opposite pair of weight vectors of weights $\alpha,-\alpha$ with $\alpha(h)=2$ must have the form
$$
 h=c(P.\mathrm{root}_i),\qquad \alpha(c(m))=P.\mathrm{coroot}'_i(m) \quad(m\in M)
$$
for some index $i$. For a Levi these need only give a subset of the ambient indices. `Full` requires such a realization for every ambient index. The Cartan and these coordinates are inputs.

`coords` sends $\Lambda$ to $\Lambda\circ c$. It is injective, and each $\Lambda$ determines a unique character of the enveloping center via `IsHarishChandraParameter`, using the shifted Verma congruence. Parameters giving the same character have coordinates in the same ambient Weyl orbit. For `Full`, the converse holds too. Also in this case a complex linear functional on $L$ annihilating brackets restricts in these coordinates to a Weyl-invariant form. This last property accounts for the Weyl invariance needed for central shifts.
