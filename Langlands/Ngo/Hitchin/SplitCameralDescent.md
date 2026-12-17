# Evaluation in split charts of the cameral family

For the local study of the cameral family in Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
§4.7, pp. 64–66, choose a line frame and an outer frame on a scheme
$Z$ over the curve $X$. Given a family of parameters $a$ over $B$,
`Langlands.Ngo.Hitchin.splitEvaluation` restricts $a$ along
$B\times_k Z\to B\times_k X$, pairs it with the projection to $Z$,
and applies `ToralTwist.Dilation.baseIso`. Projecting to the split
Chevalley base gives the resulting map $B\times_k Z\to\mathfrak c$.
The lemma `splitEvaluation_over` records that it is a $k$-morphism by
the pullback identities and compatibility of the isomorphism with the
projection to $Z$.

Write $Y$ for the twisted cameral family over $B\times_k X$. The lemma
`splitCameral_chart` identifies the pullback of $Y$ along the chart with
the split cover
$$
  \mathfrak t \times_{\mathfrak c} (B\times_k Z).
$$
More precisely, it constructs a map from this scheme to $Y$ making a
cartesian square over $Z\to X$ and commuting with projection to $B$.
The two trivializations `spaceIso` and `baseIso` intertwine the covers by
`baseIso_cover`. Their square is cartesian since both vertical arrows are
isomorphisms. Pasting with the base change squares and then pulling back
along the parameter gives the asserted square.

Suppose that $X$ is smooth and proper over $k$, that $B$ is locally
Noetherian and that both toral covers are finite. The theorem
`mem_smoothCameralOpen_of_split` puts $t\in B$ in the smooth cameral open
if every split projection to $B$ for étale $Z\to X$ with both frames is
smooth at every point over $t$. Indeed, the étale cover trivializing the
outer torsor can be refined by opens admitting line frames. A point of
$Y$ over $t$ therefore lifts to a split chart that is étale over $Y$.
The smooth locus of the split projection has open image in $Y$. Over this
image the map from that locus is a smooth surjection. Smoothness descends
by `ReducedBaseSmooth.smooth_of_smooth_comp_of_surjective`, since the
projection to $B$ is locally of finite presentation and $Y$ is locally
Noetherian. The chosen point lies in this image, proving the criterion.
