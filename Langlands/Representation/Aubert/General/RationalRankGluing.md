# Restriction and gluing on finite-length ranks

Let $G$ be a connected reductive group over a nonarchimedean local field $k$, with maximal split torus and generic cocharacter fixed. Write $C$ for the category of finite-length smooth complex representations of $G(k)$ and $j_t:C_t\to C$ for the inclusion defined by `rationalFiniteRank` at $t$. For any preadditive category $Z$ and additive functors $F,D:C\to Z$, `rationalRankRestrictionEquiv` gives a bijection

$$\operatorname{Nat}(F,D)\simeq\prod_{t\in\mathbb N}\operatorname{Nat}(F\circ j_t,D\circ j_t).$$

The forward map is restriction by left whiskering. In particular, equality of natural transformations can be tested after restriction to every rank (`rationalRankNatTrans_ext`). `rationalGlueRankIsos` assembles a family of natural isomorphisms, one for each rank, into a natural isomorphism $F\cong D$. The restriction of this isomorphism to any rank agrees with the original choice there (`rationalGlueRankIsos_restrict`).

## Construction

The proof extends the finite sums of `BlockComparison` to functors defined only on the finite-length subcategory. In `SmoothRep.finiteLengthRestrictionEquiv`, a finite decomposition has blocks indexed by $i$, each assigned a number $p(i)$. A stratum $S_t$ consists of finite-length objects, contains every finite-length object of the blocks numbered $t$, and receives only zero maps from the blocks with other numbers.

For a finite-length object $X$, the projection $v_i:X\to B_iX$ and inclusion $u_i:B_iX\to X$ exist in the finite-length category by `blockFunctor_preservesFiniteLength`. Given transformations $a_t$ on the strata, form

$$b_X=\sum_i D(u_i)\circ(a_{p(i)})_{B_iX}\circ F(v_i).$$

Naturality follows term by term from naturality of the projections, inclusions and $a_t$. A map $f:F(X)\to D(X)$ equals this sum whenever $f\circ F(u_i)=D(u_i)\circ(a_{p(i)})_{B_iX}$ for every $i$. Indeed, $\sum_i u_i\circ v_i=1_X$ by `sum_blockProj_in`, and $F$ is additive. For restrictions of a global transformation this criterion holds by naturality. Conversely, if $X$ lies in $S_t$, it holds for $f=(a_t)_X$ by naturality when $p(i)=t$ and by $u_i=0$ otherwise. This proves the inverse laws without requiring a chosen ordering of the blocks.

For `rationalAubertDecomposition`, a block indexed by an association class of standard Levi factors is assigned the cardinality of the representative subset of simple roots. `rationalAubertSupport_rank` gives the required containment and `rationalAubertSupport_hom_zero` gives vanishing. Finally, the inverse bijection assembles the forward and inverse maps of the specified isomorphisms separately. Injectivity of restriction proves that their composites are identities.
