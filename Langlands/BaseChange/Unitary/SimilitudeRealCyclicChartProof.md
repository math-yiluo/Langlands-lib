# The cyclic real chart and its norm

`regroupChart` sends an upper element to the tuple obtained by slicing both upper coordinates at each cycle index and then applying the inverse lower chart. The inverse assembles the chart values of a tuple into the two upper coordinate functions. Both maps are continuous by continuity of evaluations, and multiplication is pointwise.

The coordinate calculations follow `SimilitudeArchimedeanNormConjugacy`. The cyclic action and the diagonal unit identities give the first two claims after applying the lower chart. To compare the ordered product with the real norm, project the chart product onto each factor. Scalar multiplication is commutative and gives the finite product, while the compact coordinate gives the list product in the prescribed order. Finally, iterating the generator adds the iterate index to the coordinate index modulo $l$. The initial coordinate of the ordered norm therefore gives the same list product.
