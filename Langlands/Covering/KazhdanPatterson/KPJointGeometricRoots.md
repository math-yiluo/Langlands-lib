# Rational root sums for the finite part of the geometric discrepancy

For a signed word pair let $s_l$ denote its `jointMomentScale` and
$w$ the distinguished infinite place. The index set for
`geometricRootTerm` is the disjoint union of ordered rational diagonals
and rational scalars that are nonsquares at $w$. It is independent of the
word and of the supports of the two tests.

On ordered diagonals the summand is $s_l$ times `diagonalTerm` with
coefficients $a,j$. On exceptional scalars it is $s_l$ times
`exceptionalTerm`, the ordinary trace-zero regular term minus $e$ times
the twisted Jordan Mellin value of the compact average at the same
scalar. `exceptionalTerm_hasSum` subtracts the two sums in
`KPJointExceptionalScalar`, using anti-genuineness of the covering test.
`geometricRootTerm_hasSum` combines the result with `diagonalTerm_hasSum`.
For $n\ne 2$ or $w$ complex, `geometricRootTerm_nonexceptional` reduces
the entire sum to the diagonal component.

Assume the compatibility and volume conditions, maximal compactness,
signed mass cancellation, radial models and unitary triangles, and
split scalar and central matching of `exists_geometricConstant`.
The theorem `exists_geometricRootSum` fixes all three coefficients before
the word and the signed pair. If $d$ is the split degree factor, $r$
the positive Abel measure constant from `semisimple_abel`, and $c,e_0$
the two constants from `exists_geometricConstant`, the proof takes
$$
 a=-\frac{d r}{2n},\qquad j=\frac{c}{n},\qquad e=n e_0.
$$
With these choices the sum equals `geometricConstant`. The factor $n j$
in the diagonal formula restores the Jordan primitive coefficient $c$.
Applying `spectralAsymptotic_iff` shows that the required geometric
asymptotic is equivalent to `SpectralCorrection` for this function of
the word. A spectral representation of the sums is a separate hypothesis
in the reverse implication.
