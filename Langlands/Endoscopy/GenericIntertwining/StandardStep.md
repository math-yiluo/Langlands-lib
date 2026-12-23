# The length-additive product on the common full domain

This is the nonarchimedean integral calculation for a maximal move in AGIKMS v3, §§2.1–2.3. It uses the standard pair operators on the convergence domain and tracks the correction from the chosen representatives.

Let $a,b,w$ be lifts for the dynamic parabolics of $\chi,\psi,\xi$, with $w=baz_0$ for a central element $z_0$ in the source Levi. Fix their `Positions`, a compact model $C$, a scalar additive Haar measure, a smooth representation $A$ of the middle Levi and a parameter in `C.tripleDomain`. Identify the action transported from the source by $a$ with the corresponding unramified twist of $A$. One can take the pullback of the twisted action along the Levi isomorphism, using `Lift.pullEquiv`. For any such identification, smoothness follows by injection into the twist and pullback along that isomorphism.

## Three standard operators

* `CompactModel.standardSegment` uses `returnPair` for the outer pair with its central discrepancy.
* `CompactModel.standardSplit` uses `weylPair` for the first pair. For the second, it inserts the unit lift and applies `returnPair` with trivial discrepancy. The unit lift identification followed by the same inducing-space equivalence places the two factors at exactly the same parameter.
* `CompactModel.standardIntegralStep` uses an integral lift of the compact model, block pairing data and $b\in C.K$ to prove the three intrinsic coordinate integral formulas. Source, intermediate and target Whittaker functionals are arguments so the operators can be used in reductions. The integral formulas do not assume a comparison of those functionals.

## Product

`IntegralStep.eq_comp` proves the product for any such intrinsic step and a maximal move. To use the product-measure theorem, label the first integral's scalar coordinates by one old inversion if one exists. If there are no old inversions, both initial and intermediate block values have the same positive sign on every label. The pairing pattern then excludes a relative root negative at the source and positive in the middle. The weight-space count gives first dimension zero by `Positions.dimension_zero`. In either case, put the second dimension on the newly added label. This leaves the old sum unchanged. `IntegralStep.entryStep` reindexes the scalar measures, using dimension additivity for the total. `EntryStep.eq_comp` now gives the operator equality.

Consequently `CompactModel.standardSegment_eq_comp` gives
$$
J_w = \operatorname{Ind}(\mathrm{align}_{z_0})\circ J_b\circ J_a
$$
for the three actual operators on this parameter set. `CompactModel.exists_open_tripleDomain` supplies a nonempty open subset when $A$ is admissible of finite length and the block and move hypotheses hold. The calculation is on the simultaneous full domain and does not require analytic continuation.
