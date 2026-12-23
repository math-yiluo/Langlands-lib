# The relative adjoint quotient on the simply connected cover

The compact action in Waldspurger, *À propos du lemme fondamental pondéré tordu* (W4),
§5.4, p. 155 uses a single adjoint group. For the integral action in
`CoverInnerAction` the quotient must work on both models. The following
compatibility is a consequence of the group scheme results in the Library.

Let $R$ be a discrete valuation ring with fraction field $K$. Let $M$ and
$N$ be reductive models of $G$ and the simply connected cover $H$ of its
derived group. Suppose the composite $H\to G_{\mathrm{der}}\to G$ extends
to $j:N\to M$. For a relative adjoint quotient $p:M\to A$,
`CoverLieMotion.cover_quotient` proves that $p\circ j$ is a relative adjoint
quotient of $N$.

First pass to the generic fibre. `model_quotient` transports the quotient
along the generic identification. The adjoint target is perfect, so its
identity represents its derived group. Applying the derived map theorem for
central surjections gives a central isogeny from $G_{\mathrm{der}}$ to that
target. Perfectness of $H$ gives centrality of the composite in
`cover_isogeny`. A flat surjective map carries central points into the
centre on all test schemes. Hence the central kernel equals the full centre
when the target is adjoint. This proves `adjoint_of_isogeny` by fppf descent.

For the integral step, `relative_of_generic` applies `isIsogeny_of_generic`
to obtain flatness and surjectivity. Finite type over the noetherian base
gives the needed local finite presentation. Compare with a relative adjoint
quotient of the source supplied by `relativeAdjointQuotientExistence`.
The two generic quotients are canonically isomorphic over their common
source. Each integral kernel is flat by pullback. Its map to the other
quotient is zero over $K$, hence zero over $R$ by separatedness. This gives
both inclusions of kernel functors, including in residue characteristics
where the kernel can fail to be smooth.

Given a prescribed adjoint quotient $a:H\to B$, `coverQuotientIso`
identifies $A_K$ with $B$ by comparing the two quotients of $H$.
`coverQuotientIso_comp` uses compatibility of $j$ with the generic
identifications of the models to show that the map from $H$ through $G$
and $A_K$ to $B$ is exactly $a$.
