# A single Levi Weyl element for the leading apartment

`Langlands.Endoscopy.Weighted.Facet.leviWeylEmbedding` proves `LeviWeylEmbeddingStatement`. The proof compares the two markings of the Levi and then uses the finiteness of its Weyl group to pass from individual cocharacters to the entire fixed apartment.

The argument uses the alignment of the charts and the restriction of $s$ to $u$. It needs neither the numerical bounds nor the separate invariance, admissibility and relative Weyl membership hypotheses of the statement.

## Comparing the two markings

Apply `subsystemTransportStatement` to the original Levi chart and to its rechart by the given geometric point. The two resulting transports have the character actions of the ambient transports $t$ and $s$, respectively. The latter action also equals that of the centralizer transport $u$ by restriction. Thus an integral pairing $w$ invariant under $u$ gives a cocharacter in the changed Levi chart by `Chart.Realizes.exists_inApartment`.

In `LeviEmbedding.move_pairing`, the maximal apartment hypothesis provides a maximal split torus in the original Levi chart. Rational conjugacy of maximal split tori, applied through `exists_innerIso_comp_eq_cocharacter`, moves the cocharacter into this torus. Its new integral pairing $l$ is invariant under $t$ by `Chart.InApartment.weight_transport`.

After base change to the separable closure, `conjugate_pinned` removes each chart conjugator. The resulting cocharacters $\nu,\xi$ on the same pinned torus are conjugate. The conjugate of the pinned torus and the pinned torus both contain $\xi$. Apply `exists_centralizing_conj_of_isMaximalSplitTorus` with the map $\xi$ from the multiplicative group. Composing the original conjugator with this centralizing element gives a normalizer element whose torus automorphism $\phi$ still carries $\nu$ to $\xi$.

`weyl_pairing` uses `StarActionIndependence.exists_weyl_of_isNormalizingPoint` and `LeviCoordinates.weyl_image` to express pullback by $\phi^{-1}$ as an element $a$ of `leviWeyl D S`. Pairing gives $l(a\chi)=w(\chi)$. In particular, $w\circ a^{-1}$ is invariant under $t$.

## One element for the fixed space

For each $a$, consider the integral pairings $w$ for which $w\circ a^{-1}$ is invariant under $t$. If the same $a$ works on $x+my$ and $x+ny$ for distinct integers $m,n$, subtracting the invariance equations shows that it works on $y$ and hence also on $x$.

The finite family of these sets covers all $u$-invariant integral pairings. If a member misses some such $y$, it can be discarded. Indeed, for any invariant $x$, choose a member covering $x+ny$ for each integer $n$. Some member occurs twice and thus covers $x$ and $y$. It differs from the member to be discarded. Induction on the finite family in `uniform` now gives `move_all`.

Finally `weightImageStatement` and `mem_span_realDirection_of_invariant` express the real fixed apartment as spanned by invariant integral directions. The contragredient action sends the direction of $w$ to that of $w\circ a^{-1}$, so linearity gives `move_real`. The inclusion $S\subseteq R$ places the same element in `leviWeyl D R`. In the ambient pinning it permutes the marked roots by `permutes_roots`, which proves the root assertion on the remaining subset.
