# Transport on the image of coinvariants and its dual

`InertiaImageTransportStatement` gives functoriality and equivariance for
the image that occurs in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), §3.9, pp. 50–53. It concerns the
abelian groups and diagonalizable group schemes used after passage to
inertia coinvariants. All the dual maps are defined over an arbitrary
commutative base ring $R$.

Let $f:M\to N$ be an equivariant map of abelian groups with $I$-actions
$\rho,\tau$. Put $B=\operatorname{im}(M_I\to N_I)$ and let $q:M\to B$
be the projection. Its dual $D(q):D(B)\to D(M)$ is a closed immersion.

For a second such map $f':M'\to N'$ with group $J$, suppose that
$\delta:I\to J$, $\alpha:M\to M'$ and $\beta:N\to N'$ are homomorphisms,
$\beta f=f'\alpha$, and $\beta$ intertwines the target actions via
$\delta$. Then there is a unique $h:B\to B'$ satisfying

$$h q=q'\alpha,\qquad D(q)D(h)=D(\alpha)D(q').$$

The first identity uses the projection from $M$, and the second is an
equality of morphisms of group schemes. Equivariance of $\alpha$ is
unnecessary because the image is taken inside $N_I$.

In the second assertion $I$ is an ambient group and $S$ is a normal
subgroup, such as inertia in a decomposition group. `restrictInertiaMap`
restricts $f$ to the two $S$-actions. Write $q_S:M\to B_S$ for the
corresponding projection. There is a unique representation $\xi$ of $I/S$
on $B_S$ with

$$\xi(\bar g)q_S=q_S\rho(g),\qquad
  D(q_S)D(\xi(\bar g))=D(\rho(g))D(q_S)$$

for all $g\in I$. In particular the restriction map on dual points
commutes with the corresponding left actions, which use the inverse group
element in the displayed dual identity. The theorem supplies the quotient
action for any such ambient representation. The construction of an ambient
representation from geometry is separate.
