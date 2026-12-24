# Common coordinates for the inversion spaces

Fix a parabolic pair $S$. `RootBases S` chooses a real basis of each
weight space for its split component. This includes a harmless choice on
the zero weight space and the empty basis for every trivial space.
For a lift $b:S\to Q$ and a lift $w:P\to Q$, `inversionBasis` is the
basis of $V_w$ obtained by keeping the vectors whose translates under
$\operatorname{Ad}(b)$ belong to $V_w$, then numbering the retained
vectors by a finite interval. Here $V_w$ is `w.reverseSpace`.

This construction is derived from the independence of the split weight
spaces and the root description of $V_w$. Independence of the combined
family follows by mapping the single-coordinate vectors of the direct
sum injectively into the ambient algebra. Restriction and the adjoint
action preserve independence. To span an inversion root space, pull a
vector back by $b$, expand it in the basis for the pulled-back weight,
and transport the sum forward. The transport of the entire weight space
lies in $V_w$, so all the required terms have been retained.

For lifts $a,b,c$ with common source $S$, consider the ratios from $a$ to
$b$, from $b$ to $c$ and from $a$ to $c$. When there is no cancellation,
`inversionBasis_left` and `inversionBasis_right` put both sets of basis
vectors in the final basis via `Product.inversionSum`. On the first factor
this uses $\operatorname{Ad}(cb^{-1})\operatorname{Ad}(b)=\operatorname{Ad}(c)$.
The second factor uses the same final representative from the outset.
No normalization of the chosen bases is required for these inclusions.
