# Simultaneous globalization of a marked local Levi pair

In Arthur, *A stable trace formula III*, §7, the datum preceding Lemma 7.2
on pp. 97–98 includes a Levi, a maximal torus in the Levi and an inner
class of maps to the reference pair. `MarkedLeviCopiesStatement` gives a
construction for the comparison (7.4) starting with a marked reference
group and a single marked local twist.

Let $E/F$ be Galois of degree $d$ over a number field and let $P$ be a
finite place of $F$ with just one prolongation to $E$. Put $V=F_P$.
Take an adjoint quotient $q:G\to A$ and a maximal torus $i:T\to G$ over
$F$ with $T$ split over $E$. A `MarkedLocalTwist` over $V$ gives a group
$J$, a maximal torus $k:T_V\to J$, and a geometric chart to $G_V$ carrying
$k$ to $i_V$. Assume $J$ connected reductive and give a factorization
$T_V\to N\to Q\to J$ of $k$ through a rational Levi and its parabolic.

There is a cocharacter $\nu$ of $T$ over $F$ presenting both a reference
chain $T\to M_0\to P_0\to G$ and, by extension, the given local chain.
The presentation uses the dynamic parabolic and centralizer of the image
of the cocharacter. There are Galois extensions $K/F$ and $L/K$ with
$L=KE$, $[L:K]=d$ and $T_K$ split over $L$. For finite sets $U\subsetneq S$
of finite places of $K$, every place in $S$ is a full copy of $P$ as in
`FullCompletion.IsCopy`, with bijections on both completed fields, and
$|U|=3d\ge 3$.

A connected reductive group $H$ over $K$ has a chart $e$ to $G_K$ over
$\bar K$ satisfying the adjoint twist equation for a locally constant
cocycle $a$. The chart identifies a maximal torus $j:T_K\to H$ with
$i_K$. If the given local cocycle is identically one, $H$ can be taken
equal to $G_K$. The conclusion includes `TrivialTwistAt` at every finite
place outside $U$ and at every infinite place for the standard embeddings.

The same $\nu$ presents a third chain $T_K\to M\to P_1\to H$ factoring
$j$. Both new chains have parabolic and rational Levi inclusions and a
maximal torus in the Levi. In each, properness of the Levi is equivalent
to properness of $N$ in $J$. The ellipticity tests also agree, where the
test is that every rational cocharacter of the torus is central in the
respective Levi.

`MatchesInnerLevi` asserts that $e$ identifies the third chain with the
reference chain by unique compatible parabolic and Levi isomorphisms
over $\bar K$. Write $c$ for the resulting Levi chart. For each Galois
element $\sigma$ there is an $x\in T_K(\bar K)$ mapping to $a(\sigma)$
under the composite to $A_K$. With $u(x)$ its image in the reference
Levi, on all geometric points of $M$ we have
$$c(\sigma y)=u(x)\,\sigma(c(y))\,u(x)^{-1}.$$
For each $v\in U$, `MatchesMarkedLeviCopy` gives an isomorphism from the
completed $H$ to the extension of $J$ over $K_v$. It respects the marking
under the canonical comparison of towers, determines unique compatible
isomorphisms of parabolics and Levis, and compares the charts up to
conjugation by a geometric torus point.

The construction combines `TorusLeviGlobalizationStatement` for the
reference chain with `MarkedTwistCopiesStatement` for the twist and the
places. `TorusLeviInnerStatement` and `MarkedLeviCopyStatement` supply
the inner comparisons of pp. 100–101 in this marked setting. This step
does not construct the initial reference group or assert quasisplitness,
Assumption 5.2, or all of Lemma 7.2.
