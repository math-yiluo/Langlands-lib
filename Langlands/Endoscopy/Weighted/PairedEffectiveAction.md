# The effective quotient of paired monodromy

The good-prime condition of `Nonstandard.CommonAction.GoodAt` controls the orders of the images on the two character lattices. The finite group presenting these actions may have a larger order. To apply results with a prime-to-characteristic hypothesis on the presenting group, `ActionQuotient.effective` divides it by the kernel of the first character action.

## Actions and coefficient

Faithfulness of the weight representation identifies the action of every kernel element on the first datum with the identity. The uniqueness in `Isogeny.out12_faithful` forces the same equality on the second datum. Both actions therefore descend. The quotient of the Galois surjection is still unramified because its kernel contains the old open kernel and the inertia subgroup.

The Levi pair descends with the same two sets of roots. The rational character image of the first action is unchanged by surjectivity. Hence `coefficientTransport` preserves the paired coroot coefficient and the good-prime condition. The quotient is isomorphic to the original integral character image, so its order is prime to the characteristic. `effective_good` records these three conclusions.

## Stable recursion

For any normal subgroup acting trivially, the invariant frames, fixed flats and fixed dual torus are unchanged. The latter equality gives equality of the coroot systems used in `rootTower`. To compare initial nodes of trivial induction, apply `RootInduction.Cuts.initial_top` to the two cuts given by the Levi and the full root system. At the full cut the description by centralizer roots and relative indices depends only on the coroot system. Thus the reachable nodes agree.

`ActionQuotient.stable` extends arbitrary ordinary values on the original row by zero to all nodes and applies `StableTower.stable_below` twice. Both resulting values use the same tower at the full root system. Finally `induced_kernel` uses the integral lattice identification to show that the subgroup acts trivially on every induced datum. `induced` retains those coordinates when passing to the quotient.
