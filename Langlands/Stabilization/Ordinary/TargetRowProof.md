# Stable orbital evaluation of a target row

In `Langlands.Stabilization.Ordinary.HeightRows`, `targetRowStatement`
proves [`TargetRowStatement`](HeightRows.md). Let `V` contain every infinite
place and suppose the local quotient measures in `D.stable` are σ-finite at
each place of `V`. If `j ∈ relevant D V`, write `y = rowTarget D V j`.
For every `g : T.target.At V` the result is

```lean
targetRow D V j g = targetStable T V D.stable y (targetRealize T V harch g)
```

The height domains and auxiliary data come from the ordinary transfer
setting of J. Arthur, *A stable trace formula I. General expansions*, §1,
p. 13 and §4, pp. 58–66. The identity follows from the definitions in
`HeightRows` by comparing two realizations of the same stable orbital
integral on the auxiliary group. It makes no assertion about existence of
transfers or the modified transfer factors in (4.9).

## Height and stable representatives

For a local representative in the transversal `R`, the `stable` field gives
geometric conjugacy for the identity twist. The proof of `same_component`
transports the conjugator to the geometric fibre by `baseChangeBasePointsEquiv`.
The frame composition law makes the comparison from a component to itself
the identity. This gives the conjugacy relation used by
[`GlobalKGroup.localHeight_conj`](../Geometric/RegularOrbitLevels.md), which
expresses invariance of the local contributions of rational characters.

In `targetConj_mem`, the hypothesis on the infinite places identifies the
height domain on the designated tuple with `componentDomain` for the global
auxiliary component. Multiplying the local height equalities shows that every
`r ∈ targetReps T V b y` has the same height as `y`. Representatives of the
cosets write `targetConj T V r q` as a conjugate of `r.points`, so
`domain_normal` keeps it in the domain. Thus extension by zero evaluates the
realized test at this conjugate for every `q`.

## Expansion and integration

A pure tensor over `blocks V` has one **joint** test at infinity. It may
depend on all infinite coordinates together. `sum_places` separates a tuple
of rational representatives into its infinite coordinates and its finite
coordinates, with inverse given by joining the two families. It sums the
joint factor over the infinite tuples and applies `Finset.prod_univ_sum`
to the finite places. In `sum_classical` the map inserting the fixed component
labels is injective, so the image in `targetReps` counts each tuple once.
`targetRow_tprod` uses `OrbitalFamily.orbitalAt_tprod` and this identity to
expand the row. The [joint](../../Endoscopy/Global/JointOrbital.md) and
[local](../../Endoscopy/Global/LocalOrbital.md) stable functionals use the
half-discriminants at the original points. Their product is `targetWeight T V y`
outside the entire sum.

For each representative `r`, `classical_form` evaluates a tensor on its
conjugates. `TargetLevels.joint_apply` and `TargetLevels.place_apply` recover
the original tests on the designated summands. On a pure tensor the resulting
function is the joint orbit restriction times the product of the finite orbit
restrictions. In `classical_blocks`, the convergence fields of `b.joint` and
`b.atPlace` give integrability of these restrictions. With the given
σ-finiteness, [`integral_blocks`](HeightRowIntegrals.md) proves integrability
of their product and computes its integral using exactly the quotient
measures of `targetClassical`.

`PiTensorProduct.induction_on` extends integrability to arbitrary tensors by
scalar multiplication and addition. Now `integrateForms` gives a linear form
for each classical integral on realized tests. By `PiTensorProduct.ext`, the
pure tensor formula identifies the row with the weighted sum of these forms.
Evaluation at `g` gives the asserted identity.
