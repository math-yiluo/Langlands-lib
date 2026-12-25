# Descent of a product decomposition

`rationalFactorization` proves `RationalFactorizationStatement`, expanding
the argument by inducedness in T. Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, §2.3, Lemma 2.3.2, p. 21.

## Inducedness

`RationalFactorization.induced` intersects the given rational Borel with
the derived group using `normalSubgroupIntersection`. The resulting
geometric Borel pulls back under the central isogeny from the simply
connected cover $C$ to a geometric Borel of $C$. Indeed,
`RationalFactorization.borelPreimage` identifies its range after base change
to an algebraic closure with the inverse image of the Borel range and
applies the Borel preimage theorem for central isogenies.

Write $p:C\to G$ for the composite with the derived inclusion. The full
preimage $i:U\to C$ of the given maximal torus $j:T\to G$ lies in this
Borel by the two range descriptions. The theorem
`Choice.scInclusion_isMaximalTorus` supplies maximality. Then
`isInducedTorus_of_borelMaximalTorus` gives inducedness of $U$ from the
permutation action on the fundamental weights.

## Rational points

The multiplication morphism $(c,t)\mapsto p(c)j(t)$ is smooth by
`derivedCoverTorusProductSmooth` and surjective by surjectivity of the
cover and `derivedMaximalTorusProductSurjectivity`. In
`RationalFactorization.factor` we pull this morphism back along a point
$g$ of $G$. This gives an affine faithfully flat cover on which there is
a factorization $g=p(c)j(t)$.

`RationalFactorization.descend` compares two restrictions of this
factorization, indexed by $a,b$. The equality

$$p(c_a^{-1}c_b)=j(t_at_b^{-1})$$

shows that the coboundary of $c^{-1}$ lifts to a cocycle with values in
$U$. The induced torus form of Hilbert 90 gives a cochain $f$ on the same
cover such that $c_a^{-1}c_b=i(f_af_b^{-1})$. For the other projection
$d:U\to T$, replace $(c,t)$ by $(c\,i(f),d(f)^{-1}t)$. This preserves the
product since $pi=jd$. The first component agrees on overlaps by the
cochain equation, and the second then agrees by cancellation and the
monomorphism $j$. Both descend along the effective epimorphism, and the
product equality descends as well. Finally `ringTestSelfIso` identifies
sections over the base with the coefficient points used in the presentation.
