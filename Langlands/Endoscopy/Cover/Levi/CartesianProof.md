# Recovering a topological extension from a lift

`Langlands.Endoscopy.Cover.cartesianLift` proves `CartesianLiftStatement`.
For the two exact rows $A\xrightarrow{i}E\xrightarrow{p}B$ and
$A\xrightarrow{i'}E'\xrightarrow{p'}B'$, let $g:E\to E'$ lift $f:B\to B'$
with $gi=i'$ and $p'g=fp$. The homomorphism `pullbackLift` gives

$$L:E\longrightarrow P=E'\times_{B'}B,\qquad L(x)=(g(x),p(x)).$$

Both coordinates are continuous. If $L(x)=1$, then $p(x)=1$, so exactness
gives $x=i(a)$. Now $1=g(x)=i'(a)$ forces $a=1$ by injectivity of $i'$.
Thus $L$ is injective.

## A continuous correction

Keep a lift of the second coordinate as an extra choice by working on

$$T=\{(y,x)\in E'\times E\mid p'(y)=f(p(x))\},\qquad
  \pi:T\longrightarrow P,\quad (y,x)\longmapsto(y,p(x)).$$

The map $\mathrm{id}_{E'}\times p$ is an open quotient map because $p$ is.
The space $T$ is its full preimage of $P$, so `IsOpenQuotientMap.restrictPreimage`
shows that $\pi$ is also an open quotient map for the subspace topologies.

For $(y,x)\in T$ we have $p'(y)=p'(g(x))$. Hence $y g(x)^{-1}$ is in the
image of $i'$. Choose $a(y,x)\in A$ with

$$i'(a(y,x))=y g(x)^{-1}.$$

This determines $a(y,x)$ uniquely. The right side is continuous on $T$, so
$a$ is continuous because $i'$ is a topological embedding. Consequently
$t(y,x)=i(a(y,x))x$ is continuous. The order of multiplication gives

$$L(t(y,x))=(y g(x)^{-1} g(x),\,1\cdot p(x))=\pi(y,x).$$

Since $\pi$ is surjective, so is $L$. The inverse of the resulting
multiplicative equivalence satisfies $L^{-1}\circ\pi=t$, and therefore is
continuous by the quotient property of $\pi$. This argument needs no
continuous section of $p$, compactness of $A$, or centrality of its image.

Finally $L(i(a))=(i'(a),1)$ by the lift condition and exactness. The two
coordinates determine every value in the subgroup $P$, hence determine the
continuous multiplicative equivalence uniquely.

## Relation to double covers

Kaletha, *On L-embeddings and double covers of tori over local fields*,
§5.1, Definition 5.1.1 and Fact 5.1.2(1), p. 1258, gives the cartesian
square for a lift of central extensions of torus points by a finite abelian
kernel. The proof above allows nonabelian bases, as in the pullback defining
the twisted Levi cover in Definition 6.4.1(1), p. 1283. It assumes a lift is
given. Lemma 6.4.2 on that page supplies a lift in the maximal torus setting.
The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
