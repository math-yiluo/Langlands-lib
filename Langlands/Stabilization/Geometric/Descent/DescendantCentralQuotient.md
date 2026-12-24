# The central quotient of a descendant component

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–13, uses the inverse image of a neutral centralizer for descent
with central data. This module derives the quotient description on the
chosen component from that inverse image.

Write $q:G_i\to Q_j$ for the original projection with induced central
kernel $Z$. Given $s\in G_i(F)$ and an identification $E$ of $H_l$ with
$q^{-1}(C)$ for $C=\operatorname{Cent}_{Q_j}(q(s))^\circ$,
`GlobalDescendant.projection` sends $H_l$ to $C$ by the second pullback
projection. Composing with the inclusion of $C$ recovers the original
projection after the inclusion of $H_l$ (`projection_comp`).

The pullback projection is an fppf quotient with kernel the original
$Z$ embedded in the preimage. Transport across $E$ identifies this
embedding with `E.center.embed l`, giving `quotient_projection`. The
closed immersion of $C$ into $Q_j$ gives affineness and local finite
type. Reductivity of the central quotient then gives connected
reductivity of $C$. `centralQuotient` collects these conclusions and the
properties of the induced kernel. The full centralizer may be disconnected.

For two central quotients with the same embedded kernel, affineness
of the groups gives quasi-compact projections. Fppf quotient comparison
therefore gives a unique isomorphism compatible with the two projections
(`CentralQuotient.existsUnique_iso`). In `existsUnique_projectionIso` this
identifies the distinguished quotient component of any supplied global
extension of $H$ with kernel `E.center` with $C$. Existence of the global
extension on all components is a separate issue.
