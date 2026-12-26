# Proof of the compact coordinates for the unipotent integral

`Langlands.Endoscopy.Weighted.Unramified.raoChartStatement` proves
[`RaoChartStatement`](RaoChart.md). It applies the theorem
`raoChart_of_sectionData`, which derives `RaoChartStatement` from
`RaoSectionDataStatement`, to `raoSectionData` of the module
`Langlands.Endoscopy.Weighted.RaoDensityProof`, which proves
`RaoSectionDataStatement` (see [the square root density](RaoDensity.md)).
The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

Notation is that of the statement page. Fix a `RadicalOrbit` with
$G(F)$ a topological group and `RaoData` $D$. Write $X=F^\alpha$,
$Z=F^\beta$, $V=F^J$, $N$ for the unipotent radical, $a$ for the shift
from the torus $(F^\times)^I$ to the Levi points, $\xi$ for the Levi
parameter, $e:(X\times Z)\times N\to V$ for the coordinate map, $h$ for
the test on $Y\times G(F)$ and $d$ for the density `raoDensity D.O D.P`.
Let compact $T_0\subseteq X$ and $L_0\subseteq N$ be given. The lemma
`RaoData.exists_box` constructs the `Box`.

## Continuity

1. The map $b\mapsto a(b)$ from the torus to $G(F)$ is a group
   homomorphism, the composite of $a$ with the inclusion of the Levi
   points. The torus $(F^\times)^I$ is a topological group. A
   homomorphism of topological groups that is continuous at one is
   continuous (Mathlib's `continuous_of_continuousAt_one`). Applied to the
   field `shift` this gives `continuous_shift`.
2. The map $\varphi(x,n)=\xi(x)n$ from $X\times N$ to $G(F)$ is
   continuous, being a closed embedding (field `closed`). The inverse of
   $e$ is continuous (field `inverse`).
3. `RaoData.u_eq`: by definition of `RaoData.u`,
   $$u(b,y,w)=h\bigl(y,\ a(b)\,(\xi(x)\,n)\bigr),\qquad ((x,z),n)=e^{-1}(w),$$
   using that the inclusion of the Levi points is multiplicative, and
   associativity.
4. `RaoData.continuous_argument`: by 1 and 2 and continuity of
   multiplication in $G(F)$, the argument
   $(b,y,w)\mapsto\bigl(y,\ a(b)\,\xi(x)\,n\bigr)$ of $h$ in 3 is
   continuous on the torus times $Y\times V$.

## The compact sets

By Mathlib's `exists_compact_mem_nhds`, there is a compact neighborhood
$U$ of one in the torus. The torus is a finite product of copies of
$F^\times$, which is locally compact since $F$ is. Put
$$A=a(U),\qquad B=\operatorname{pr}_2(\operatorname{tsupp}h),\qquad
Q=\varphi^{-1}(A^{-1}B).$$
$A$ is compact by continuity of the shift. $B$ is compact since $h$ has
compact support (field `compact`). $A^{-1}B$ is compact, as the product
of two compact subsets of a topological group (`IsCompact.inv`,
`IsCompact.mul`). $Q$ is compact because preimages of compact sets under
a closed embedding are compact (`IsClosedEmbedding.isCompact_preimage`).
Put
$$T=T_0\cup\operatorname{pr}_1(Q),\qquad L=L_0\cup\operatorname{pr}_2(Q).$$
They are compact and contain $T_0$ and $L_0$.

`RaoSectionDataStatement` applies to `D.dx`, `D.τ`, `D.O`, `D.P` with the
fields `isOpen`, `nonzero`, `dilation` and `point`. It gives the
measurability of $d$, the countability of its range, σ-finiteness of
$\nu=d\,dx$, the concentration of $\nu$ on $O$ and the equality
$\nu(X)=(dx\otimes\tau)(X\times Z)$. Applied to the compact $T$, it
gives the restriction identity on $T$ and a compact $K\subseteq Z$ with
$d\le\tau(K)$ on $T$ and either null singletons for $\tau$ or $d=\tau(K)$
on $T$. These fill the measure fields of `Box`.

Put $W=\{0\}\cup e\bigl((T\times K)\times L\bigr)$. It is compact as $e$
is continuous (field `forward`), nonempty, and contains
$e((x,z),n)$ for $x\in T$, $z\in K$, $n\in L$.

## Local constancy and support

*Local constancy* (field `lc`). Let $y\in Y$ and $w\in V$. The function
$h$ is locally constant (field `smooth`), so $h$ is constant near the
value of the argument in item 4 at $(1,y,w)$. By continuity of this
argument, $u(b',y',w')=u(1,y,w)$ for $(b',y',w')$ near $(1,y,w)$, using
item 3 on both sides.

*Support* (field `support`). Let $b\in U$, which holds for $b$ near one.
Suppose $h\bigl(y,a(b)\xi(x)n\bigr)\ne0$. Then $(y,a(b)\xi(x)n)$ lies in
the support of $h$, so $g=a(b)\xi(x)n\in B$. Hence
$$\varphi(x,n)=\xi(x)n=a(b)^{-1}g\in A^{-1}B,$$
since $a(b)\in A$ and so $a(b)^{-1}\in A^{-1}$. Thus $(x,n)\in Q$, and
$x\in\operatorname{pr}_1(Q)\subseteq T$ and
$n\in\operatorname{pr}_2(Q)\subseteq L$. The bound is uniform in $y$, as
required.

The theorem `raoChart_of_sectionData` introduces the data of
`RaoChartStatement` and applies `RaoData.exists_box`.
