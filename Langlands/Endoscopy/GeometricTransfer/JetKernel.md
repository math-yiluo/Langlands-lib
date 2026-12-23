# The kernel on a finite family of continuous local duals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.7, pp. 134–135, lists three kinds of relations for the sum of geometric transfers. The proof here combines the continuous dual argument of `JetEquations` with the finite product construction of `JetFamily`. The hypotheses concern the localization diagram of I.5.9, pp. 138–140.

A `JetModel.Distributions` for a test localization $p:X\to E$ gives a space of distributions and a linear equivalence with the continuous dual $E'$. For example, a choice of Haar measure can enter this equivalence. Its evaluation map `eval` embeds the distributions in $X^*$ by pullback along $p$. For local maps commuting with localization of the global maps, `eval_transpose` identifies the transpose on distributions by evaluation on global tests. Injectivity of the local map implies surjectivity of the transpose by continuous duality in the closed coefficient models.

`tuple` gives the product of the distribution spaces these coordinates, since a continuous form on a finite product is the sum of its components. `Diagram.jetSum_pairing` gives the sum formula for the transpose `jetSum` applied to an elliptic family. `jetSum_surjective` requires injectivity of the local test map.

For each equation $k$ of `Diagram.Equation`, `jetRelation` is the transpose of its continuous local map. `jetRelation_pairing` identifies its evaluations on global tuples with pullback under `equationMap`. The three cases are

* induction from an irrelevant Levi,
* induction from an occurrence of a pair after taking the part complementary to the automorphism average,
* the difference of inductions from two occurrences after taking the average.

The two occurrences can belong to one elliptic datum. `jetSum_kernel` proves that the kernel inside the family of distribution spaces is the algebraic sum of these ranges. It assumes commutation with localization for transfer and for the equations, and that the local test image is the intersection of the equation kernels. The proof embeds the family in the global dual. `map_ker_transpose` computes the image of the kernel there. `Diagram.jet_kernel` identifies it with the three families of relations, and `map_range_transpose` identifies each relation range in the same coordinates. Injectivity of evaluation gives equality before embedding. This argument leaves the construction of the geometric local models and the determination of the local test image separate.
