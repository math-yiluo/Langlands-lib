# Self-dual measures for adjacent ranks

`SelfDualSupercuspidalComparison` fixes all three matrix measures as products of the given self-dual measure. Its two natural number indices are the ranks minus one.

`selfDualSupercuspidalComparison_adjacent` assumes the exact forward factor for the smaller block. For unitarizable supercuspidals the proof chooses invariant forms normalized by their Whittaker pairings. The compact scalar cover of a larger-block coefficient and the unequal-rank JPSS equation give the reflected stable coefficient identity. Comparing this identity at forward factor one with the reflected gamma product cancels the shared factor and the first central sign, yielding the desired comparison directly with the self-dual measure.

Real determinant twists unitarize both supercuspidals and preserve genericity, supercuspidality, and the central sign. The two spectral twist laws transport the result back without changing any measures. `selfDualSupercuspidalComparison_reverse` uses the reflected signed comparison and the inverse character. Finally, the rank-one normalization and invariance of conductor under negation give `selfDualSupercuspidalComparison_one_two` in both orders at conductor zero.
