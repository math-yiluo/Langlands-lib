# A common smoothing space on the automorphic quotient

`HasCoverSmoothing` records properties of a closed invariant subspace $M$ of
$L^2$ on the Kazhdan–Patterson automorphic quotient. The image of every
smooth cover test whose translated radical integrals vanish for all standard
families of lifts lies in $M$. For every closed subspace $W$ of $M$, if an
operator on $W$ acts there by integrating a smooth cover test, it is
Hilbert–Schmidt. Here the integral uses `kpTraceCoverIntegral` with its
covering Haar measure.

`exists_coverSmoothing` constructs such an $M$ for a nonzero finite invariant
measure, under the topological and rational lift assumptions of
`KPTraceCoverHaar`. Use the standard lifts supplied by
`exists_kpTraceCoverIntegral_hilbertSchmidt` with ambient $L^2$ as source.
Take $M$ to be `cuspidalSmoothingSpace` for those lifts and the compatible
quotient measure. The closedness, invariance and range assertions follow
from `KPSectionCoverSmoothing`.

For the last assertion, extend the operator on $W$ by zero on its orthogonal
complement. Each output is obtained by smoothing an input in $W$, namely
the orthogonal projection of the original vector. The defining property
of $M$ supplies the pointwise cuspidality needed by the Hilbert–Schmidt
criterion. Restricting the resulting operator back to $W$ preserves the
Hilbert–Schmidt property by the ideal inequalities.
