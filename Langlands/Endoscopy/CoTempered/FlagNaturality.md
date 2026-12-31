# Naturality of the two identifications at zero

The comparison of the two composites in AGIKMS, Theorem 6.5.1, p. 114, uses two naturality squares. The first concerns the reordering arrows and the second concerns the quotients onto the maximal inductions. `TensorData.natural` verifies them for the middle and outer flags in the rational rectangle, under the following tests.

* At the marked parameter both reorderings lie in the integral region, with equal quotient measures and equal normalization scalars. The inducing isomorphism at the sorted flag transports through the two changes of inducing coordinates to `middleValue`. The test on a pure tensor compares this map on the right inner evaluation with left inner evaluation after the GL operator.
* The extension on the maximal inducing module sends the projected tensor $q(u)\otimes p(t)$ to $q(Uu)\otimes p(t)$ in the given coordinates. Here $U$ acts on the standard GL module, $q$ is its projection and $p$ is the residual projection.

For the first square, `middle_value` extends the pure tensor test by linearity and evaluates the middle slice at one. `reorder_square` passes the sorted identification through the right integral using `target_integral`, then puts back the target inducing identification and applies the left integral formula. The two lifts agree for the frame. For the second square, `quotient_square` extends the projected tensor identity by linearity and applies it to every inner slice of the section.

`IntegralDiagram.tensor_natural` combines the squares for the identification `markedIdent`. The maps of the concrete long images agree with the maps used here by `first_slice`, `second_slice` and `middle_slice`. Slice evaluation determines each of the three maps. The result is independent of the maximal operator assigned to the diagram. It requires no scalar comparison between that operator and the refined one.
