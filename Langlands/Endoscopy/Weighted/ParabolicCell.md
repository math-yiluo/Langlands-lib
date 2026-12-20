# Quotient Haar measure on one parabolic cell

`ParabolicCellStatement` isolates the change of variables in Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*,
§5.3, pp. 1787–1788, leading to (3). This module states the measure identity.
The source is `waldspurger-2009-changement-integrales-ponderees`, SHA-256
`583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.

In the notation of those pages take $G=L_d$, $M=L'_d$, $U=U'_d$,
$K=L_{d,v'}$ and $n=n_F$. The groups $A$ in $M$ and $H$ in $G$ are the
two copies of $T_X$. In particular $M$ here denotes the Levi of
$Q'_d\cap L_d$. The Levi indexing the weight in the source does not enter
the measure computation.

The statement allows any second-countable locally compact Hausdorff groups
with their Borel structures and closed group embeddings $i:M\to G$,
$j:U\to G$. The image of $M$ normalizes the image of $U$. For the compact
open subgroup $K$ assume that $i(a)j(b)\in K$ implies $i(a)\in K$.
This implies $j(b)\in K$ as well, so this condition expresses the
factorization of the intersection with $K$ used on p. 1788.
The closed stabilizers are identified by a topological group isomorphism
$e:A\to H$ induced by $i$. Haar measures on the two stabilizers are right
invariant and correspond under $e$. Both quotients carry supplied measures
$\nu$ on $A\backslash M$ and $\omega$ on $H\backslash G$ satisfying
`QuotientIntegration.IsCompatible` with their respective Haar measures.

Let $C=i(M)j(U)K$, $R$ the image of $Cn$ in $H\backslash G$, and
$c=dm(i^{-1}K)\,du(j^{-1}K)$. The statement asserts that $R$ is open,
$0<c<\infty$ and the map
$$
 (Aa,b,k)\longmapsto H i(a)j(b)kn
$$
pushes $c^{-1}(\nu\otimes du\otimes dg|_K)$ to $\omega|_R$. Here $dg|_K$
is the restriction of the ambient Haar measure on $G$. Thus $c^{-1}$ is
exactly the constant $c_1$ in (3), with no probability normalization of the
compact integral. The map is defined for $k\in G$ and the measure restricts
this coordinate to $K$.

One way to derive the formula is to translate $dg|_K$ by $i(a)j(b)$ and
integrate over $(a,b)$. Outside $C$ the resulting density vanishes. At
$i(a_0)j(b_0)k_0$ use $a=a_0a'$ and then $b=b_1b'$ with
$j(b_0)i(a')=i(a')j(b_1)$. Left invariance and the factorization at $K$
give the density $c$. The nonnegative Weil formula transfers the density
to the quotients because the same subgroup measure occurs on both sides.
Right translation by $n$ preserves $\omega$. This derivation requires no
choice of a global system of double coset representatives. Constructing
such a system and verifying the group factorizations at a given facet are
separate geometric questions.
