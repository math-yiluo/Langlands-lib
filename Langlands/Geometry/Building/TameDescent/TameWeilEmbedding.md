# Descent across maximal unramified fields assuming the torus comparison

`Langlands.Geometry.Building.TameWeilEmbeddingStatement` isolates the
cyclic extension step in positive-depth descent. It is a conditional
formulation derived from Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §9.11, Proposition 9.11.1(1) (pp. 385–386), Theorem
12.7.1(1), Proposition 12.8.5 and §12.9.1 through Proposition 12.9.4
(pp. 463–465 for §12.9). The point is to separate the comparison on tori
from the other parts of descent.

Let $K$ and $L$ be the maximal unramified fields of nonarchimedean local
fields $F$ and $l$ respectively. Suppose $L/K$ is cyclic Galois of finite
degree prime to the residue characteristic of $F$. The upper order is
Galois invariant and restricts to $d$ times the lower order for a positive
integer $d$. No extension of $F$ by $l$ is required.

Assume the following comparison for every $L$-torus $T$ and $K$-torus
$U$ with an isomorphism $U\simeq\operatorname{Res}_{L/K} T$, with the
affineness and local finite type hypotheses in Lean. For every $r>0$,
the induced isomorphism $U(K)\simeq T(L)$ carries the minimal congruent
filtration subgroup at $r$ onto that at $dr$. The use of $dr$ accounts
for the two orders, each normalized in its own field. This hypothesis
concerns all points of the Weil restriction.

Take a connected reductive $K$-group $G$ and an $L$-group $Q$ with an
isomorphism $f:Q\simeq G_L$. Give them building data $B,C$ with torus
centralizers of the chosen maximal split tori. Suppose the Galois group
acts on the upper reduced building by chart isomorphisms along coefficient
conjugation transported through $f$. There is an injective map $I$ from
the lower reduced building onto the fixed locus. It is equivariant for
scalar extension followed by $f^{-1}$ on points.

For each $g\in G(K)$ one can choose $h\in Q(L)$ and an affine map $a$
of apartments so that $I(gx)=h a(x)$ in the respective charts for every
apartment point $x$. At every $r>0$, take the upper minimal congruent
Moy–Prasad group at $a(x),dr$, conjugate by $h$, and map by $f$. This
subgroup of $G_L(L)$ is stable under coefficient conjugation. Its preimage
in $G(K)$ is the conjugate by $g$ of the lower group at $x,r$.
