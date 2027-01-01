# Central perturbations under a covering

`CoverPerturbedLaws` is the calculation for each summand before passage
to the limit in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.3.3, p. 350. It uses `ArthurData.perturbedJ` with
the common quotient by the neutral Levi centralizer of the original
point. The measures and the Levi double-class number are fixed throughout
the perturbation. The calculation applies to any point with the data
specified here, including the unipotent case of the lemma.

The hypotheses include `ArthurTermsStatement` and the adjoint weight
condition for the target, so that the terms at general positions near one
are absolutely convergent. `LeviHeights` matches Levi indices by a bijection
preserving the initial Levi and specifies `IwasawaMatch` there and at each
larger Levi. The right translate in a larger Levi is the image of the
original representative. The compact subgroup upstairs may depend on the
representative. The point embedding is fixed. The comparisons on the
quotients and the open sets are `CommonSheets` and `LeviPassage`, with
the star open set invariant under conjugation. On this set the star tests
are the corresponding conjugated restrictions.

Eventually off the target root walls, for any matching star parameters
and every Levi index, the target integral divided by the double-class
number is the average of the star integrals with coefficients
\(\omega(i(u))\). The predicate `MovingPoint` requires projection of the
central perturbations, membership of the translated star point in the
Levi neighborhood and equality of the discriminant factors of the moving
semisimple parts. This statement compares the integrals before inserting
the correction coefficients.
