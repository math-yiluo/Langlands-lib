# The Jacquet norm obstruction from annihilating polynomials

`KPComparisonJacquetNormObstruction` proves the non-unitarizability obstruction of the non-integer branch with finite filtrations on whose graded pieces the tested elements act by scalars. This module proves the same obstruction from annihilating polynomials of the tested elements. Central-character splitting can supply annihilating polynomials for the tested Jacquet actions, without a filtration of the Jacquet module of \(\pi\) itself.

## Polynomials and eigenvectors

These statements concern a complex vector space \(W\) and an endomorphism \(T\).

- `Langlands.ModuleEnd.exists_eigenvector_of_aeval_eq_zero`: if \(W\) is nonzero and a nonzero polynomial \(p\) annihilates \(T\), some root \(c\) of \(p\) is an eigenvalue of \(T\). The proof is by strong induction on the degree. A nonzero constant does not annihilate a nonzero space. Otherwise \(p = (X - r) q\) for a root \(r\) (`IsAlgClosed.exists_root`). Either \(q(T) = 0\), and a root of \(q\) is a root of \(p\) by induction, or some \(q(T)y \neq 0\) is an eigenvector with eigenvalue \(r\).
- `Langlands.ModuleEnd.linearFunctional_aeval`: if a linear functional \(f\) satisfies \(f(Ty) = a f(y)\), then \(f(p(T)y) = p(a) f(y)\).
- `Langlands.ModuleEnd.isRoot_of_eigenfunctional`: consequently the scalar \(a\) of a nonzero such functional is a root of every polynomial annihilating \(T\).

## The opposite Jacquet obstruction

`Aubert.General.not_isUnitarizable_of_oppositeJacquet_polynomial_norms` has the setting of `not_isUnitarizable_of_oppositeJacquet_graded_norms` (module `OppositeJacquetEigenfunctional`). There is a group \(G\), a subgroup \(M\) normalizing closed subgroups \(U\) and \(O\), and an element \(g\) commuting with \(M\) with an opposite Iwahori contraction basis. The moduli of \(U\) and \(O\) on \(M\) are reciprocal. Let \(A\) be admissible with nonzero normalized \(U\)-Jacquet module. Let a nonzero polynomial \(p\) annihilate the action of \(m \in M\) on that module. Let a polynomial \(p'\) annihilate the action of \(m'\) on a representation \(X\) linearly identified with the normalized \(O\)-Jacquet module, the identification carrying \(m\) to \(m'\). Suppose \(\lVert c\rVert^{-1} < \lVert c'\rVert\) for all roots \(c\) of \(p\) and \(c'\) of \(p'\). Then \(A\) has no invariant positive form.

An invariant positive form would give an eigenvector of \(m\) with eigenvalue a root \(c\) of \(p\), which is nonzero since \(m\) acts invertibly. By `exists_oppositeJacquet_eigenfunctional`, it would also give a nonzero eigenfunctional on the opposite module with scalar \(\overline{c}^{-1}\). Transported to \(X\), that scalar is a root of \(p'\), and its norm \(\lVert c\rVert^{-1}\) contradicts the inequality.

## The comparison word

- `IsComparisonLastLabelPolynomial k a b p` (definition): every root of \(p\) has norm `reducibilityComparisonCenteredNorm k a b x` = \(b^{x - e}\), where \(x\) is the last label of some comparison shuffle (`IsReducibilityComparisonShuffle`) and \(e\) is the mean of the comparison word.
- `IsComparisonFirstLabelPolynomial k a b p` (definition): every root of \(p\) has the centered norm of the first label of some permutation of the comparison word.
- `kp_not_isUnitarizable_of_comparisonJacquetPolynomials`: the statement of `kp_not_isUnitarizable_of_comparisonJacquetNorms`, with the two filtrations replaced by annihilating polynomials. Let \(k\) be a positive integer, \(k < a < k+1\), \(0 < b < 1\), \(w\) a lift of the block reversal matrix of a block shape \(B\), and \(g\) an element commuting with the covered Levi with an opposite Iwahori contraction basis. Let \(\pi\) be an admissible genuine representation with nonzero normalized Jacquet module \(X\) along \(B\), and \(z\) an element of the covered Levi. Suppose a nonzero polynomial with `IsComparisonLastLabelPolynomial` annihilates \(z\) on \(X\), and a polynomial with `IsComparisonFirstLabelPolynomial` annihilates the reversed element `kpReverseLeviEquiv σ B w hw D z` on the normalized Jacquet module along `B.reverse`. Then \(\pi\) is not unitarizable. The proof applies the opposite Jacquet statement through `kpOppositeNormalizedJacquetReversalIso` and `kpParabolicModulus_mul_opposite`, as in the filtration version. The inequality of norms is the one proved there: a comparison shuffle ends with the label \(0\), so the reciprocal norm of its last label is \(b^{e}\). Every first label is at most \(a\), and \(2e - a = k(k + 1 - a)/(k + 2) > 0\) because \(k > 0\) and \(a < k + 1\); so its norm exceeds \(b^{e}\). The positivity of \(k\) is essential: for \(k = 0\) the word \([a, 0]\) has both norms equal to \(b^{a/2}\).

This is the opposite-Jacquet argument of the non-integer case in the proof of Lapid and Mínguez, Appendix A, Lemma A.3 (manuscript pp. 46–47), followed by Kaplan, Lapid and Zou, §7.1 (printed p. 1082).
