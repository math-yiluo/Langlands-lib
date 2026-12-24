# The ordinary character after restriction of the action

Halleck-Dubé, Definition 16.1 and the proof of Proposition 16.3
(pp. 149–150), use the invariant of a rational class in the weighted
orbital integral. Definition 16.9 (p. 153) uses the character at the
places in a partial product. `RootInduction.local_character` gives the
local character in the chart convention of `InducedCharacter` and
`OrdinaryEvaluation`. Thus for a transporter from the pinned base point
to the representative, the coefficient uses $g^{-1}\tau(g)$ and evaluates
the inverse dual point in the cup-normalized coordinates.

The proof adapts the argument in `InducedCharacterProof` to the actions
$\rho\circ f$ and $\sigma\circ f$ at a decomposition subgroup. The two
Weyl corrections to the Galois action on a regular toral representative
agree after composition with the respective actions, by freeness in the
ordinary Levi. The correction on the inducing side lifts to an automorphism
fixing the dual point. Its product with $\rho(f(\pi(g)))$ fixes the point
as well. By the lattice pairing this yields a fixed dual point on the
centralizer torus in the chosen chart.

For another chart over the same inducing orbit, the chart change has the
same Weyl element as the orbit change, again by freeness. The lift fixing
the dual point identifies the two evaluations on cocharacters. Pulling
back the fixed dual point along the isomorphism of centralizer tori
preserves the character by the chart comparison in `InducedCharacterProof`.
This proves the evaluation in every chart. The construction uses no
ellipticity assertion for the local actions.

`DecomposedPlace.character` chooses the resulting class function and
`isCharacter` proves its specification. It is unique by
`DecomposedPlace.IsCharacter.unique`.
