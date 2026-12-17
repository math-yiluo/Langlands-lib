# The marked split cameral family

`Langlands.Ngo.Hitchin.markedSplitCameral` proves
[`MarkedSplitCameralStatement`](MarkedSplitCameral.md). The construction combines
both lifts at the rational point of the curve, as in the pointed cameral setting
of Ngô §§5.3–5.4.

## The section and its uniqueness

Write $S$ for the pointed scheme, $c$ for the parameter pulled back to $S$ and
$m=(\mathrm{id}_S,x)$ for the fixed mark on the curve family $S\times_k X$.
The two projections of the family show that forming the fixed mark commutes
with any change of parameter scheme (`mark_map`). Apply this to the map
forgetting the toral lift. Evaluating $c$ at $m$ then agrees with evaluating
the original parameter along `regularMark` after projection from the pointed
scheme. By `pointed_toral_isPullback`, this is the image under $\pi$ of the
tautological toral lift. The projection lands in `regularAt` by construction,
so $m$ lies in `regularOpen X rs c`. These are the two conclusions of
`pointed_value`.

The lemma `split_mark` works over any test scheme. Given compatible toral and
frame coordinates over a map to the curve family, first lift that map into
the cameral cover and the splitting cover separately. Then pair the two
lifts in their fibre product. For uniqueness, `IsSplitMark` prescribes the
parameter coordinate, while the frame determines the curve coordinate by
projection to $X$. Hence any other solution has the same map to the curve
family. The two lift coordinates now determine both factors by pullback
uniqueness and thus determine the point of the product. Applying this to
$m$, the tautological lift and the constant frame $r$ gives a unique section
$b$ whose projection to the family is $m$.

## Cover properties and group action

The splitting cover is finite étale and surjective, hence flat. The instances
`splitCameral_finite` and `splitCameral_flat` apply, and `split_surjective`
uses stability under base change and composition. For `split_etale`, restrict
the composite through the cameral cover to the regular open. The first map
is a restriction of the étale projection from the product. The second is
étale by `CameralReducedProof.etale_restrict_pullbackSnd` applied to $\pi$.

`DeckSections.IsSplitting.pullback` transports both splitting conditions by
naturality of the pullback adjunction on geometric points. For a test over
the regular open, `cameral_torsor` projects two cameral points to the toral
scheme. They have the same regular characteristic. `SimplyTransitiveOver`
gives the unique translating group element there. The equivalence
`baseChangePointsEquiv` transports it to the pulled back group, and
`invariantPullback_act` and injectivity of the projection on these test
points give the required equality and uniqueness. On geometric fibres,
`split_torsor` combines this with the splitting conditions using
`DeckSections.action_simplyTransitive`. The deck transformation carries the
first frame to the second, and the second frame identifies the translating
element with an element of $W$.

A geometric fixed point anywhere on the split cover forces the deck component
to be the identity by freeness on frames and `DeckSections.right_eq_one_of_fixed`.
Thus the element belongs to the image of $W$ in $W\rtimes D$. In `fixed_pow`,
raising it to $|W|$ gives the identity by `pow_card_eq_one'`. This positive
exponent is invertible in $k$ by hypothesis. No invertibility condition on
$|D|$ is used. These facts supply the torsor and tameness fields of
`MarkedCoverFamily`, with the specified action, regular open, point and section.
