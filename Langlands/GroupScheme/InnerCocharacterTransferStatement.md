# Transport of a cocharacter to a quasi-split inner form

Let $G$ have a quasi-split inner form $G^*$ over a field $K$ of characteristic zero,
and let $B$ be a Borel subgroup of $G^*$ over $K$.
`Langlands.GroupScheme.InnerCocharacterTransferStatement` says that for any
cocharacter $m$ of $G$ over $K$ there is a cocharacter $\nu$ of $G^*$ over $K$ with
$B\subset P(\nu)$ and a local isomorphism $\varphi:G^*\to G$ on a finite Galois
extension $L/K$ carrying $\nu$ to $m$.

For each $\sigma\in\operatorname{Gal}(L/K)$ the change of identification is conjugation
by some $g_\sigma\in Z_{G^*}(\nu)(L)$. More precisely, for any test scheme with map $a$
to the cover, the identification at the composite of $a$ with the cover map for $\sigma$
is $\varphi_a\circ\operatorname{Int}(a^*g_\sigma)$. The statement asks for these lifts
individually. They need not satisfy the cocycle identity in $G^*$.

This is a geometric step in comparing the two zero-weight spaces of an inner pair.
Its origin is the uniqueness of the dominant representative of a cocharacter in a fixed
Borel pair. As in `QuasiSplitIsotropicTwistSplitLineReductionOnCoverStatement`, that
uniqueness gives Galois invariance. For a general inner form the cocycle takes values in
the adjoint quotient, so one allows a finite Galois refinement to lift its values. The
cocharacter can be trivial or have nontrivial kernel.
