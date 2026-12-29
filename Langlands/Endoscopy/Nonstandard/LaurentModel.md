# An integral full Levi model in the prescribed frame

`LaurentModelStatement` isolates the model construction needed in
`LaurentPinnedStatement`. It applies over a nonarchimedean local field
$F$ of prime characteristic $p$ with a map from a field $k$ to its ring
of integers. The finite group action on the root datum preserves the
base, and $p$ does not divide the Weyl group order. The inputs include a
full Levi, an unramified quotient onto the acting group, a Euclidean
frame for the real cocharacters, and an induced diagram. A right torsor
over the ring of integers comes with a frame over the separable closure
of $F$. Galois acts on the frame by right translation through the given
quotient.

The conclusion supplies an unramified stable Lie family with that diagram.
At its full row the Levi inclusion is the identity up to equality of the
two group schemes. `PinnedFrame` gives a split pinned group over $k$ with
an identification of its based root datum and a lift of the given action
to based automorphisms. Twisting the scalar extension of the group by the
pinned action and the original torsor gives the family's integral model
up to isomorphism.

`pinnedGenericIso` composes the base change comparisons, the chart at the
given frame, the integral model isomorphism and the generic identification.
Under this composite the split torus inclusion agrees with the geometric
Levi torus inclusion followed by the Levi embedding. The torus isomorphism
also identifies the characters. On the family side these are the Levi
coordinates applied to the inverse of the diagram's lattice map.

This is an internal refinement of the ambient model construction in
`Weighted.LocalModelFrame` and `Weighted.LocalModelFromAmbient`. Retaining
the geometric isomorphism and its character formula allows the toral
point in the chart of the family to be compared with the split
characteristic map in the frame of `Ngo.Nonstandard.PinnedOrbit`.
