# Integral toral coordinates over the diagonal chart

Let $A$ be the coordinate ring of the first affine chart of the diagonal
cover. Let $L$ contain the cover function field and let $X$ be the vector
of a generic toral lift in $L$. The section components on this chart
are in $A$. Evaluation on these components after applying the inverse
polynomial generator isomorphism gives an $A$-valued point of the Levi
quotient. Its extension to $L$ agrees with the image of $X$ because
the two agree on every generator.

`vector_isIntegral` applies `LeviQuotientChart.lift_isIntegral` to this
equality and to the linear polynomial for each character. That integrality
lemma uses finiteness over the Weyl invariants. Hence `integralVector`
takes values in the integral closure of $A$ in $L$.

For any ring homomorphism from that closure into a field, `reduction`
composes the integral character values with the homomorphism. This is a
toral vector since the character values add. `specializes` records this
coordinatewise. For an automorphism over the cover field, the character
action on the integral vector agrees with the action on its values,
by the generic lift's evaluation identity and injectivity of the inclusion
into $L$. Thus an automorphism preserving the chosen residue map fixes the
reduced vector, as shown in `reduction_action`.
