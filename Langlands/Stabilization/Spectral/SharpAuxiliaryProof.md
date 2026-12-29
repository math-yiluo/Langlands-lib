# Computing the auxiliary factor

`sharpAuxiliary` proves the local step of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, volume II, X.8.1, p. 1242, preceding (6).

`EllipticKernel.project_unit` uses `sharpOrdinary` and `sharpTwisted` in
the two direct presentations. In the restriction of scalars presentation,
apply `sharpRestriction` separately to each elliptic row composed with
transport. It factors through elliptic restriction by coordinate evaluation.
Thus the entire vector of elliptic coordinates after transport vanishes.
Each presentation gives membership in the specified set.

Since the new place lies outside the old level, it lies outside the original
ramification set. `DiscreteTests.units` identifies the corresponding factor
before projection with the class of the local compact. Unfolding the global
projection and substituting the trivial local component gives exactly the
local projection computed above.
