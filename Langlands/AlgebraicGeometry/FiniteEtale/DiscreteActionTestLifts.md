# Connected tests of a geometric action realization

`DiscreteActionRealization.testHomEquiv` identifies maps over the base from
an arbitrary connected locally noetherian test to the orbit-cover union
with the elements fixed by the test's fundamental group at a given
geometric point. The map of fundamental groups is transported to the
reference point by the inverse of the supplied path. The construction
factors the scheme map through its unique summand and applies the finite
étale fibre correspondence there. Path transport conjugates the group
action, so the fixed elements of the summands combine to give the stated
fixed subset of the original action.

The forward map is geometric evaluation by `testHomEquiv_val`.
`testValue_comp` computes evaluation after precomposition with another
test map. `testValue_pathPushforward` uses the evaluation formula on each
summand to compare two points on the same test. Appending the pushed path
exactly accounts for the change of point.
