# An idèlic criterion for three-place vanishing

`Langlands.Stabilization.Ordinary.Local.TorusNormVanishingStatement` gives
a sufficient condition for the conclusion of Arthur, *A stable trace formula
III*, §8, Lemma 8.1, pp. 118–124. It combines the sum (8.2) and inversion
(8.3) with a comparison of three local insertions via the Galois norm.

Let $E/F$ be a Galois extension of number fields with group $G$. Write
$J_E$ for the idèles, $C_E$ for the idèle classes and $N$ for the Galois
norm on the diagonal tensor representation. Let $M,D$ be integral
$G$-modules with $D$ free. Take $a\in H^2(G,M)$ satisfying
`Langlands.Tate.IsTateClass` and three equivariant maps $f,g,h:M\to J_E$.
Their images of $a$ in $H^2(G,C_E)$ must agree (`TorusNorm.classImage`).
Write $f_D$ for $f\otimes 1_D$ restricted to invariants
(`TorusNorm.insertTensor`), and similarly for $g_D,h_D$.

Let $T,R$ be topological abelian groups and take an additive map
$$
L:(J_E\otimes D)^G\longrightarrow T^3\times R.
$$
For each $d\in D$, suppose $j\mapsto L(N(j\otimes d))$ is continuous
and kills the idèles `TorusNorm.away V S` for finite sets $V,S$ of finite
places of $F,E$, respectively. These idèles are trivial at infinity and on
$S$, and integral units outside $S$ above places outside $V$ that do not
split completely. For every $t\in T$ require a single $x\in(M\otimes D)^G$
whose three images under $Lf_D,Lg_D,Lh_D$ are $(t,0,0,0)$, $(0,t,0,0)$
and $(0,0,t,0)$, respectively.

Let $P$ be the image of $(E^\times\otimes D)^G$ under principal inclusion
and $L$. Suppose $A\subset T$ is dense, open and stable under negation,
$B\subset R$ is open, and some point of $\overline P$ has last coordinate
in $B$. For complex functions $e,c$ continuous on $A,B$ respectively,
assume $e(x)+e(-x)=0$ for $x\in A$ and
$$
e(x)+e(y)+e(z)+c(r)=0\qquad ((x,y,z,r)\in P\cap(A^3\times B)).
$$
Then $e$ vanishes on $A$.

The intended $M$ is the local multiplicative group at a place with full
decomposition group and $D$ is the cocharacter lattice. The remaining
local data and discrete coordinates for the boundedness condition in (8.2)
can be carried in $R$. The criterion assumes the class, coordinate and
regularity properties above. Applying it to a specific torus requires
verifying them. It uses agreement of the three images modulo $\overline P$
and a common exponent there, without asserting the full isomorphism (8.7).
