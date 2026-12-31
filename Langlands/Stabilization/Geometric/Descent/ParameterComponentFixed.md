# The fixed component factor on a common torus

For James Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 40–41, Proposition 3.1(iii), this calculation gives the component factor by taking fixed points of the geometric quotient described in `ParameterComponentKernel`.

In a matched pair, the common torus has an action of the absolute Galois group from its original rational structure. `componentAction` is the action on geometric components transported from this action on the Weyl group. `fixedComponents` consists of its fixed points. The torus matches are geometric. Comparing this action with descent from a particular rational endoscopic representative needs additional compatibility of the torus identification.

The upper realization supplies a Galois lift acting on the common dual torus. Conjugating a matrix representative in the upper endoscopic dual by this lift proves `intersection_invariant`. On the lower group, invariance of the connected Weyl subgroup makes the transport independent of the lift of a component to the intersection. The formula `conjugateComponent_map` then proves the group action laws by surjectivity of the component map.

For an intersection element $w$, `fixed_iff` tests whether $w^{-1}\sigma(w)$ lies in the connected Weyl subgroup for each $\sigma$. The other requirements of `representatives` follow from normality and the fact that the intersection fixes the dual parameter. Hence `fixedMap` has image precisely the fixed components. Its kernel is the restricted neutral Weyl subgroup. The quotient by this kernel gives `fixedEquiv`, and `order_fixed` substitutes the resulting cardinality into the outer order comparison. This argument allows a fixed coset without a fixed lift.
