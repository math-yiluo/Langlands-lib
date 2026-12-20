# Proof of stable central projection

`stableProjection` first uses the rank identity for a based datum
and the integral equivalence of character lattices to transfer the
rank bound to every torus identification. `descentValuation` then
gives positivity of both projections. `retainsUnit_of_projections`
turns this into the test criterion.

In `stableProjection_of_unit`, apply `modelComparison` at each reached
node. The splitting there and the initial splitting have the same
image under the central differential. Its injectivity, from
`descentValuation`, gives equality of the two pairs of components.
This proves the node assertions, including equality of the \(r\)'s.

For the last step of Waldspurger §5.7, `stable_of_nodes` uses
`fixedDual` to get surjectivity on the fixed tori and agreement of
root evaluations. `parameterTower` gives finiteness and the matching
of proper classes, children and fixed center indices. Restrict the
relation of equality of root sets to reached nodes. The child clause
of `Reached` ensures that the same matching works on this relation.
Apply `StableTower.transport` with multiplier one. The class sums
are needed only on this relation, so arbitrary extensions away from
it work. In particular the extensions by zero give equality at the
initial node.
