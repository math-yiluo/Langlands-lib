# Exactness and the relative lift on rational points

`LeviPointLawsStatement` gives the topological extension properties of
Definition 6.4.1(1) and the last step of Lemma 6.4.2 in T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J. Math.
148 (2026), p. 1283. The cartesian conclusion applies Fact 5.1.2(1), p. 1258,
to a possibly noncommutative target. The source is
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

Let $F$ be a locally compact Hausdorff field with continuous ring operations,
$K$ a field extension with a topology, $M$ connected reductive over $F$, and
$T$ a torus. For any morphism $q:M\to T$ and datum $D$ with `D.IsDoubleCover`,
the assertion gives continuity of $q$ on points and says that `D.LeviCover q`
is a locally compact Hausdorff topological group. It is a central short exact
extension of $M(F)$ by $\mu_2(\mathbb C)$ with covering projection. The first
projection is continuous. The sign and the continuous splitting over $\ker q(F)$
are $a\mapsto(i_D(a),1)$ and $m\mapsto(1,m)$.

For any torus $S$, morphism $j:S\to M$ and datum $C$ with `C.IsDoubleCover`,
let $g$ be a continuous lift of $qj$ fixing the signs. Then $j$ on rational
points and $l=\texttt{leviLift}(g)$ are continuous. The two coordinates of $l$
are $g$ and $j p_C$, and $l$ fixes the signs. It is injective if $j$ on points
is. Moreover $x\mapsto(l(x),p_C(x))$ is a continuous multiplicative
equivalence, unique with these coordinates, to the pullback over $S(F)$.

For the application $q$ is abelianization and $j$ is a maximal torus. Fact
6.1.7(1) and Proposition 5.5.1 supply the intended $g$ on the complementary
roots. Its construction is separate from this assertion, as is the
verification of `IsDoubleCover` on the two tori. The full torus cover in
Lemma 6.4.3 is a different input.
