# Weyl image from the finite simple operators

In the complex inverse Weyl evaluation model, take \(q=b^2\) with
\(b\in\mathbb C^\times\) and \(q\ne 1,-1\). Suppose the \(z_i\) are
pairwise distinct and nonzero and \(z_i\ne qz_j\) for \(i<j\). The
joint torus eigenbasis \(e_w\) has sign evaluation \((-1)^{\ell(w)}\).
Take a coordinate operator \(R\) from \(z\circ v^{-1}\) to \(z\)
satisfying the intertwining covariance identities with sign
multiplier \((-1)^{\ell(v)}\).

The identity section is cyclic in this model.
Indeed, a simple left ascent sends the delta vector at \(w\) to the
delta vector at \(sw\). Removing left descents therefore reaches every
delta vector from the identity. Torus covariance and the sign multiplier
give \(R\delta_1=e_v\). Since \(R\) commutes with the finite simple
operators, its image is generated under them by \(e_v\).

Let \(S\) be a proposed set of indices containing \(v\). Suppose it
is closed under the simple transitions whose off-diagonal coefficient
is nonzero, and that each other index in \(S\) is reached from one of
smaller inversion count by such a transition. For \(s=(i,j)\) adjacent,
the coefficient of \(e_{sw}\) in the simple action on \(e_w\) is
\((u-qv')/(u-v')\), where \(u=z_{w^{-1}i}\) and \(v'=z_{w^{-1}j}\).
The simple generator
formula makes the span of \(\{e_w:w\in S\}\) stable, so it contains the
image. Conversely, from an eigenvector at a predecessor, subtracting
the diagonal term and dividing by the nonzero off-diagonal coefficient
gives the eigenvector at the next index. Induction on the inversion
count gives the other inclusion.

The criterion uses the action formula in Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires, un lemme fondamental*,
V.3(2), printed p. 868, and the block reversal image in V.5, printed
p. 870.
