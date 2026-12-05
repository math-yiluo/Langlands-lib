# Comparing two positive reducibility points on a Kazhdan–Patterson cuspidal line

Let \(\rho\) be an irreducible quasicuspidal genuine representation of the Kazhdan–Patterson cover of \(\mathrm{GL}_r(F)\), \(r > 0\). A positive reducibility point of \(\rho\) is a real \(s > 0\) such that some metaplectic tensor product of \((\rho, \rho\nu^s)\) on the shape \((r, r)\) has reducible normalized induction (`IsKPPositiveReducibilityPoint`, module `KPComparisonNonIntegerBranch`). This module reduces `KPCuspidalReducibilityPointUniquenessStatement` (module `KPTwoCuspidalProductInputStatements`) to the case of an integer ratio.

## Statement

- `KPIntegerRatioIrreducibilityStatement` (definition, a proposition): in the setting of `KPCuspidalReducibilityPointUniquenessStatement`, the following holds for every irreducible quasicuspidal genuine \(\rho\) of rank \(r > 0\). For every real \(s\) and every positive integer \(k\), the numbers \(s\) and \(s(k + 1)\) are not both positive reducibility points of \(\rho\). This file states it and does not prove it.

## Results

- `eq_of_isKPPositiveReducibilityPoint`: for \(\rho\) as above, suppose that for no positive integer \(k\) both \(s\) and \(s(k + 1)\) are positive reducibility points of \(\rho\). Then any two positive reducibility points \(s, s'\) of \(\rho\) are equal. If, say, \(s < s'\), put \(a = s'/s > 1\). `exists_reducibilityComparison_interval` gives a positive integer \(k\) with \(k < a \le k + 1\), and \(s' = sa\). If \(a < k + 1\), `false_of_nonInteger_reducibility_ratio` gives a contradiction. If \(a = k + 1\), the hypothesis does. The case \(s' < s\) is symmetric.
- `kpCuspidalReducibilityPointUniqueness_of_integerRatio`: `KPIntegerRatioIrreducibilityStatement` implies `KPCuspidalReducibilityPointUniquenessStatement`. The hypotheses of the latter say that \(s\) and \(s'\) are positive reducibility points of \(\rho\), where the twist \(\rho\nu^s\) in that statement is `kpLineTwist s ρ` by definition. The previous result then applies.

This is the case distinction \(n < a < n + 1\) versus \(a = n + 1\), with \(n = \lceil a\rceil - 1\), in the proof of Lapid and Mínguez, Appendix A, Lemma A.3 (manuscript pp. 46–47), which Kaplan, Lapid and Zou, §7.1 (printed p. 1082), follow for Kazhdan–Patterson covers.
