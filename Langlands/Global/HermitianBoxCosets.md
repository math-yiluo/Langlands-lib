# Finite frame tests as sums over lattice cosets

`frameBoxGroup` equips the triple product of the completed lattice with its additive subgroup structure. `exists_frameBox_periods` shows that every compact open set of finite frames has a full lattice box of translation periods. Apply the tube lemma to addition on the product of the singleton zero and the compact set. Intersect the resulting neighborhood of zero with its negative to obtain an open subgroup of periods containing that intersection.

Take the integral span of a rational basis and form the compact box of its completion. The quotient of this box by its intersection with the period subgroup is finite, since it is both compact and discrete. Multiplication by its cardinality takes the box into the period subgroup. The completion of the scaled lattice is contained in the scaled completion since the latter is compact and contains the corresponding diagonal vectors.

`compactOpenFrameTest_eq_sum` projects the set into the discrete quotient by this smaller box. The image is finite. Choose a representative of every class in the image. At a given frame exactly one shifted box contributes if its finite part belongs to the set, and all terms vanish otherwise. This gives a finite decomposition independent of the real Schwartz factor.

`hasCompactOpenPhaseSums_of_boxes` applies `IsFrameFourierBox.summable_shift` to each summand and `HasSummableFramePhases.sum` to the finite sum. It assumes the Fourier box property for every full lattice, an invertible coefficient, an involution of the second kind and invertibility of nonzero elements of the simple algebra. This derives the summability hypothesis of `IsFrameProductNormalization.exists_finite_disintegration` from those conditions.
