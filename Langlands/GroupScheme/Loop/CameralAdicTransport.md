# Transport between Kostant centralizers over a complete ring

`LieTransport` records a group element $g$ and a tangent element of the
stabilizer of $\epsilon(d)$ whose image in the ambient Lie algebra equals
$\operatorname{Ad}(g)\epsilon(c)$. This is the intermediate conjugacy in
Ngô, Lemma 3.5.4, with $g$ acting on the left. The parameter of the
transported vector is $c$ even though its tangent element belongs to the
centralizer at $d$.

`CameralFrameMap.exists_lieTransport` works over a reduced ring complete
for an ideal $J$. It uses a twisted Kostant pair in good characteristic,
an affine twisted group, a surjective cameral cover, and a root evaluation
normalized by the Kostant pair. The two parameters must have dense common
regular locus and agree modulo $J$. The map from frames at $d$ to frames
at $c$ must preserve the outer frame and reduce to the identity. Then
there is a `LieTransport` with $g$ equal to the identity modulo $J$.

The tautological stabilizer property for the twisted Lie chart gives a
lift of $\epsilon(c)$ to a tangent element at $c$. Pulling this tangent
element along the map on frames gives the desired tangent element at
$d$. Its image $y$ has invariant $c$ by `vector_invariant`, and
`vector_reduction` shows that $y$ reduces to $\epsilon(c)$. The orbit
map from the group times the parameter space to the Lie scheme is
smooth by `twistedRegularOrbit` and affine since the source is affine
over the base and the target separated over it. Thus
`AdicOrbit.exists_conjugator` lifts the special point $(1,c)$ over $y$.
The invariant forces the parameter of the lift to be $c$, giving the
claimed identity for its group coordinate.
