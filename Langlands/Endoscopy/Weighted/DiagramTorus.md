# The isogeny from the connected fixed torus to the quotient torus

Waldspurger, *À propos du lemme fondamental pondéré tordu*
(`waldspurger-2009-twisted-weighted-fl`), §5.3 p. 151 and §6.3
p. 170, uses the **inverse** on rational cocharacters of the natural map
from $T^{\theta,0}$ to $T_{/\theta}$. See also
*L'endoscopie tordue n'est pas si tordue, intégrales orbitales*
(`waldspurger-endoscopie-tordue-2006-manuscript`), §3.6 (1)–(3)
p. 33. `Langlands.Endoscopy.Weighted.DiagramTorusStatement` gives the
lattice calculation at this step of the isogeny chain.

Let $L=D.Y$ and $L'=D'.Y$ be the integral cocharacter lattices of two
[based root data](../Nonstandard/PairedRootData.md). Write $s$ for
`diagramTwist θ`, the left action on $L$ of an automorphism of the first
root datum. This uses the inverse of the contravariant coweight map.
`DiagramTorusQuotient D D' θ n π` requires a positive period $n$ of $s$
and a surjection $\pi:L\to L'$ whose kernel is the saturation of
$(1-s)L$. In the application $\pi$ incorporates the torus identification
from the quotient to the first endoscopic side, including transport to
the chosen Borel pair. The cocharacter lattice of the quotient torus is
torsion free, which accounts for the saturation.

The statement asserts that the restriction of $\pi$ to $L^s$ is
injective with image containing $nL'$. For any commutative ring $k$
in which $n$ is a unit, let $\pi_k$ and $s_k$ denote extension of
scalars to $k$. There is a unique $k$-linear map

$$
  j:k\otimes_{\mathbb Z}L'\longrightarrow k\otimes_{\mathbb Z}L,
  \qquad s_k j=j,\qquad \pi_k j=1.
$$

These two equations define `IsDiagramInverse`. The statement also
asserts $j\pi_k x=x$ for $s_k$-fixed $x$ and gives the lift formula

$$
 n\,j(1\otimes\pi(x))=1\otimes\sum_{i=0}^{n-1}s^i x .
$$

The sum on the right is `diagramNorm`. It kills $(1-s)L$ by
telescoping, hence kills its saturation because $L$ is torsion free.
This accounts for the independence of the lift. In particular the
formula applies over $\mathbb Q$ and over any characteristic-zero
field. Use over a ring of integers requires the unit condition.
Identifying the summands coming from the centres and the simply
connected groups, and comparing the Galois actions of their chosen
Borel pairs, require further arguments.
