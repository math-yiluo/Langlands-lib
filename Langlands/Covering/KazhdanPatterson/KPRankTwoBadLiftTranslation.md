# Translations attached to bad rational lifts

`coverConjugatorTest` evaluates the covering test on the conjugate of a rational lift by a lift of an ordinary determinant norm one conjugator. The group upstairs has already been divided by the lifted positive split centre.

The projection kernel is killed by the covering degree $n$. This follows by taking the representative of determinant norm one in `kpTraceCoverSplit` and using the corresponding property of the adelic covering kernel. If the projected conjugator centralizes the rational element, its lift commutes with the rational lift up to this central kernel. The $n$th power of the lift therefore commutes exactly. This proves `coverConjugatorTest_pow`.

If the rational lift fails the goodness condition, `exists_conj_eq_inl_mul_of_not_good` gives a conjugate differing by a nonidentity coefficient. Projection of this conjugator to the determinant norm one group lies in the ordinary centralizer. For an anti-genuine test the translation factor is the inverse character value of that coefficient, which differs from one by faithfulness. `exists_badLiftTranslation` shows this same factor works after left multiplication by any $n$th power in the ordinary centralizer.

For a regular semisimple rational element the ordinary adelic centralizer is commutative. The preceding translations therefore commute with its rational subgroup. `coveringClassPeriod_bad_eq_zero` applies `projectedClassPeriod_zero_of_translation` on a compact window under the hypothesis that each centralizer element can be adjusted by an $n$th power to preserve membership in the window on the projected support. This is the cutoff version of the central conjugation argument in `KPTraceBadOrbits`.
