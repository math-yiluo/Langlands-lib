# Fixed points and positive depth for a cyclic Weil restriction

`Langlands.Geometry.Building.CyclicWeilDescentStatement` combines a fixed-point
embedding with a positive-depth group comparison. Let $F$ be a nonarchimedean
local field and $K$ its maximal unramified extension. Let $L/K$ be a finite
Galois extension with cyclic Galois group $\Theta$ and degree prime to the
residue characteristic. The Lean formulation takes $L$ with a $K$-algebra
structure, so it need not be presented as an intermediate field in a chosen
separable closure. Put $H=\operatorname{Res}_{L/K}(G_L)$ for a connected
reductive $K$-group $G$.

The hypotheses give an action $\theta$ of $\Theta$ on $H$, a map $c:G\to H$
representing its fixed points, and their behavior under $H(K)\simeq G(L)$.
The action on points is coefficient conjugation and $c$ on points is scalar
extension. The statement takes building data for $G$ and $H$ over $K$ with
torus centralizers of their maximal split tori, and a building action $\rho$
compatible with $\theta$ by chart isomorphisms.

There exists an injective $c$-equivariant map $I$ of reduced buildings with
image exactly the $\rho$-fixed points, satisfying the apartment clause of
`MaximalUnramified.IsFixedPointEmbedding`. In addition, for every $g\in G(K)$
there are $h\in H(K)$ and an affine map $a$ between the base apartments with
$I(gx)=h a(x)$ for every apartment point $x$, suppressing the chart maps.
For each $r>0$, the conjugate by $h$ of the minimal congruent Moy–Prasad group
at $a(x)$ and depth $r$ is $\theta$-stable. Its preimage under $c$ is the
conjugate by $g$ of the group at $x$ and depth $r$. The same $h,a$ work for
all $x,r$. Both filtrations use the order of $K$. Identifying the group on
$H(K)$ with a filtration defined using the normalized order of $L$ is a
separate comparison.

This is a derived statement motivated by Kaletha and Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Theorem 12.7.1(1) (pp. 458–459), Proposition
12.8.5 (pp. 462–463), §12.9.1 and Proposition 12.9.4 (pp. 463–465), with the
authors’ corrections of 1 November 2024 (p. 48 on Proposition 12.8.5 and
p. 50 on Definition B.10.8). It specializes the group comparison to positive
constant depths and omits the integral model conclusion. This module states
the result only.
