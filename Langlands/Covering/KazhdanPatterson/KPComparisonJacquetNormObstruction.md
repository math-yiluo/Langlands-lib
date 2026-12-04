# The Jacquet norm obstruction for a nonintegral ratio

The comparison word of `KPReducibilityComparisonProfiles` has labels
\(a, k, k-1, \dots, 0\) with mean \(e = (k(k+1)/2+a)/(k+2)\).
`reducibilityComparisonCenteredNorm k a b x` is the real number
\(b^{x-e}\), the norm attached to a label \(x\) after centering.

`kp_not_isUnitarizable_of_comparisonJacquetNorms` implements the obstruction
from the last and first blocks in the nonintegral case of the reducibility
comparison. The cover has coefficient group the \(n\)-th roots of unity of a
nonarchimedean local field, with \(n\) nonzero in the field, and the genuine
representation \(\pi\) is admissible. The parameters satisfy \(0 < k\),
\(k < a < k+1\) and \(0 < b < 1\). An element of the cover projects to the
block reversal matrix, and a second element \(g\) commutes with the covered
Levi and has an opposite Iwahori contraction basis for the upper and lower
covered radicals. The upper normalized Jacquet module of \(\pi\) for the
block shape is nonzero. A covered Levi element \(z\) acts on finite
filtrations of the upper normalized Jacquet modules for the block shape and its
reversal. On the first it acts by graded scalars \(c_i\), and its block
reversal acts on the second by graded scalars \(c'_j\). Every \(|c_i|\) is the
centered norm of the last label of some comparison shuffle, and every
\(|c'_j|\) is the centered norm of the first label of some permutation of the
word. Then \(\pi\) is not unitarizable.

The last label is zero in every comparison shuffle, so the reciprocal of
each \(|c_i|\) is \(b^e\). Every first label is at most \(a\).
The inequality \(a < k+1\) gives \(a < 2e\), so each \(|c'_j|\) is
strictly greater than \(b^e\).

`kpParabolicModulus_mul_opposite` makes the two radical moduli reciprocal, so
the normalized opposite Jacquet pairing applies. Block reversal identifies the
tested action on the opposite Jacquet module with the action on the reversed
upper module. An invariant positive form would give a nonzero opposite
eigenfunctional at the inverse conjugate of an upper graded scalar, by
`Aubert.General.not_isUnitarizable_of_oppositeJacquet_graded_norms`. The
graded norms exclude that eigenfunctional.

## Sources

- Lapid and Mínguez, *On parabolic induction on inner forms of the general
  linear group over a non-archimedean local field*, Appendix A with Tadić,
  Lemma A.3, manuscript pp. 46–47.
- Kaplan, Lapid, and Zou, *Classification of irreducible representations of
  metaplectic covers of the general linear group over a non-archimedean local
  field*, §7.1, printed p. 1082. DOI `10.1090/ert/659`.
