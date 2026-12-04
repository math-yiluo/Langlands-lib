# The Jacquet profiles of the socle of the comparison word are comparison shuffles

The setting is the same as in `KPSocleAdjacentOrder` and `KPSoclePairOrder`, with \(m = k + 2\) blocks. We have a cover of \(\mathrm{GL}_{(k+2)d}(F)\) given by a central two-cocycle `σ` with values in the \(n\)-th roots of unity, and a local splitting `D`. `B` is the uniform shape `BlockShape.uniform (k + 2) d hd`, and \(I\) is its root subset. The comparison word of `KPReducibilityComparisonProfiles` has the labels \(a, k, k - 1, \dots, 0\) at the positions \(0, 1, \dots, k + 1\). `IsReducibilityComparisonShuffle e` says that the permutation \(e\) keeps the labels at the positions \(1, \dots, k + 1\) in order and puts the label at position \(0\) before the label at position \(k + 1\). In terms of `ProfilePrecedes`, these are the conditions \(e^{-1}(1) < \dots < e^{-1}(k + 1)\) and \(e^{-1}(0) < e^{-1}(k + 1)\).

## The reordering

`reducibilityComparisonReorder k` (definition) is the cycle `Fin.cycleRange k` of `Fin (k + 2)`. It sends \(j \mapsto j + 1\) for \(j < k\), \(k \mapsto 0\), and fixes \(k + 1\). As a block permutation conjugating the uniform Levi (`kpUniformWord`), it moves the label at position \(j + 1\) to position \(j\) for \(j < k\), and the label at position \(0\) to position \(k\). So the comparison word \([a, k, \dots, 1, 0]\) becomes \([k, \dots, 1, a, 0]\), in which \(a\) and \(0\) are adjacent. `reducibilityComparisonReorder_apply_self` and `reducibilityComparisonReorder_apply_last` record that it sends \(k\) to \(0\) and fixes \(k + 1\).

## The theorem

`HasKPUniformProfile.isReducibilityComparisonShuffle`. Let \(A\) be an irreducible cuspidal representation of `kpStandardLevi σ I` on which the center acts by a regular character, and let \(V\) be an irreducible socle of its normalized induction to the whole cover, which is assumed to have finite length. Suppose:

- for every \(p\) with \(1 \le p \le k\), the normalized induction of \(A\) to the covered Levi merging the blocks \(p\) and \(p + 1\) (root subset of `BlockShape.adjacentMerge B p hp`) is not irreducible;
- the normalized induction of `kpUniformWord hd σ D A (reducibilityComparisonReorder k)` to the covered Levi merging the blocks \(k\) and \(k + 1\) is not irreducible.

Then every Jacquet profile \(e\) of \(V\) relative to \(A\) satisfies `IsReducibilityComparisonShuffle e`.

For the first condition, `Fin.strictMono_iff_lt_succ` reduces the monotonicity to consecutive labels \(p, p + 1\) with \(1 \le p \le k\). These follow from `HasKPUniformProfile.adjacent_lt_of_not_isIrreducible`. For the second condition, `HasKPUniformProfile.conj_lt_of_not_isIrreducible` with \(g\) the reordering and the blocks \(k, k + 1\) applies, because \(g(k) = 0 < k + 1 = g(k + 1)\). It gives that the label \(0\) comes before the label \(k + 1\).

In the comparison of two positive reducibility points \(s < s'\) of a cuspidal \(\rho\) (Lapid and Mínguez, Appendix A, Lemma A.3, followed by Kaplan, Lapid and Zou, §7.1, after Proposition 7.2), \(A\) is the tensor product of the twists \(\rho\nu^{a s}, \rho\nu^{k s}, \dots, \rho\) with \(a = s'/s\) and \(k < a \le k + 1\). The products of consecutive factors \(\rho\nu^{(j+1)s} \times \rho\nu^{js}\) and the product \(\rho\nu^{a s} \times \rho\) are then reducible; transferred to the intermediate covered Levis, this gives the hypotheses. The conclusion is the statement of that proof that every term of the minimal Jacquet module of the socle \(\sigma\) is one of the words \(\varrho_i\), with \(\rho\nu^{a s}\) inserted into the descending string before its last term.
