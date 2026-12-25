# Solving the subtraction equation

The proof extracts the recursion common to Mœglin–Waldspurger, vol. 2,
VIII.2.2(1), p. 957 and VIII.2.5, p. 960. It treats the finite systems
of transfers and coefficients specified in [StableTheta](StableTheta.md).

Unfold the well-founded fixed point once and evaluate the sum of linear
maps. This gives `subtract_apply`. The linear lift is a right inverse of
the projection by construction. The difference between a lift of the
projection of $x$ and $x$ itself therefore belongs to the kernel of the
projection. Killing this difference gives the forward implication of
`descends_iff`. In the converse direction, a class in the kernel projects
to zero, where the linear stable map vanishes. Applying this equivalence
term by term gives `subtract_of_lower` for arbitrary representatives.

For `formula_iff`, suppose a stable family satisfies the equation.
Induct on the dimension of the group to identify its pullback with
`subtract`. For each proper term, apply the induction hypothesis to a
lift of the transfer and cancel projection against lift. Evaluating the
result on lifts shows that the family equals `stable`. The kernel
criterion now follows at every group. Conversely, that criterion and
`subtract_apply` give the equation immediately.

The theorem `stableThetaStatement` proves `StableThetaStatement` as the
conjunction of `subtract_apply`, `descends_iff`, `subtract_of_lower` and
`formula_iff`.
