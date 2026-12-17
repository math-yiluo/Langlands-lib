# The open of étaleness in the target

For a morphism of schemes $f:X\to Y$, `etaleTargetOpen f` is the union of the
opens $U\subseteq Y$ for which $f^{-1}U\to U$ is étale. Thus a point belongs
when some neighbourhood has this property (`mem_etaleTargetOpen`). The
condition concerns the whole inverse image, including every point in every
fibre over the neighbourhood.

The restriction to this union is étale. Indeed each of its points lies in
one of the defining opens. Restricting twice to nested opens gives the same
morphism up to isomorphism as restricting directly to the smaller one.
Zariski locality on the target therefore gives `etale_restrict_etaleTargetOpen`.
The same identification gives stability on smaller opens, so
`le_etaleTargetOpen_iff` characterizes inclusion by étaleness of the restriction.

This auxiliary definition serves the linear spectral family in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §5.1, pp. 90–91. Applied
to the incidence map forgetting a root, it singles out coefficients over
which the root cover is étale. The construction only uses locality of
étaleness. It makes no assertion about a polynomial discriminant formula.
