# Ellipticity and equality of the two integral lattices

In Mœglin–Waldspurger (MW), vol. 2, VII.4.5, p. 808, the comparison of the coefficients for a covering requires

$$
i(G,G')\tau'(G)^{-1}\tau'(G'_1)
=i(G_\star,G'_\star)\tau'(G_\star)^{-1}\tau'(G'_{\star,1}).
\tag{4}
$$

The proof on p. 809 reduces the left side to
$|\operatorname{Out}(\mathbf G')|^{-1}\operatorname{covol}(\mathcal A_{G,\mathbb Z})\operatorname{covol}(\mathcal A_{G',\mathbb Z})^{-1}\tau'(C_1)$.
Ellipticity gives an integral isomorphism $X^*(G)^\Gamma\simeq X^*(G')^\Gamma$, so the covolumes cancel. The same calculation applies on the other side. `CoveringEllipticLatticeStatement` states the integral isomorphism and covolume calculation in character coordinates, including a converse criterion for the centre inclusion. It does not assert the full comparison (4).

## Character coordinates

Take $P=X^*(Z(\widehat{G'}))$ and $Q=X^*(Z(\widehat G))$, finitely generated abelian groups with actions $\rho,\tau$ of $\Gamma$. The equivariant surjection $r:P\to Q$ is dual to the inclusion of the ambient dual centre into the endoscopic dual centre in the untwisted case. No assumption that $P$ or $Q$ is torsion-free is needed.

`fixedDual ρ` consists of the invariant homomorphisms $P\to\mathbb C^\times$ with the topology of pointwise convergence. A point of this group belongs to $Z(\widehat G)$ precisely when it kills $\ker r$, by surjectivity of $r$. Thus `ellipticCentreInclusion ρ r` is the condition

$$
(Z(\widehat{G'})^\Gamma)^0\subseteq Z(\widehat G).
$$

This is the centre condition for ellipticity in these coordinates. The statement works with the two character modules and does not construct them from a matrix realization of an endoscopic datum.

With the definitions of `Langlands.Stabilization.Descent.CoveringLeviIndex`, `characterPullback ρ τ r hr` is

$$
f:\operatorname{Hom}(Q,\mathbb Z)^\Gamma\longrightarrow
\operatorname{Hom}(P,\mathbb Z)^\Gamma,\qquad \chi\longmapsto\chi\circ r.
$$

These two lattices identify with $X^*(G)^\Gamma$ and $X^*(G')^\Gamma$. The first conclusion states that the centre inclusion is equivalent to bijectivity of $f$. The forward implication is the step used by MW. The converse follows because integral functionals on coinvariants detect their quotient by torsion, and characters in the identity component kill that torsion.

## Covolumes

Under the centre inclusion, the dual map $f^\vee:\mathcal A_{G',\mathbb Z}\to\mathcal A_{G,\mathbb Z}$ is bijective. MW use measures transported by the identification of the real spaces (p. 808). In common coordinates, if $j$ embeds the ambient integral lattice into the measured real space, the endoscopic lattice is represented by $j\circ f^\vee$. The statement gives equality of their images and of their `ZLattice.covolume` for the same measure. In fact the range identity holds for every integral linear map $j$ to a normed additive group and the covolume equality holds for any measure there. Only the case of lattice embeddings and a common Haar measure is needed here. The normalization of VII.4.1 permits this common covolume to differ from one.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.1, p. 796, VII.4.4, p. 805, and VII.4.5(4), pp. 808–809. `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
