# The central torus in a descendant component

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–13, uses the original central data on the inverse image of the
neutral centralizer. This module derives the embedding on the component
identified with that inverse image.

For a central extension $q:G\to Q$ with kernel $Z$ and a rational point
$s$ of component $G_i$, let $E$ identify $H_l$ with the inverse image in
$G_i$ of the neutral centralizer of $q(s)$. The map
`GlobalDescendant.centerEmbedding` embeds $Z$ into this preimage by the
kernel inclusion for a subgroup preimage, then uses the inverse of $E$
to land in $H_l$. The kernel used in the quotient presentation agrees
with the global kernel by the defining equality of a global extension.

`centerEmbedding_comp` recovers the given embedding of $Z$ into $G_i$
by composing with the descendant inclusion. Because this inclusion is
closed and monic, closedness and centrality follow from the corresponding
properties of the original embedding. These arguments concern the single
component $H_l$ and use no connectedness hypothesis on the full centralizer.
