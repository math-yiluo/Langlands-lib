# Matched compact tests for the signed geometric discrepancy

`KPTraceCoverData.SignedWordPair` records the compact ordinary and covering tests for one outside word, with a common signed source at infinity. Its `pair` field identifies the two test functions as the split averages in `kpJointSplitPair`. The finite functions are locally constant with compact support at every finite place and agree with the units off a finite set.

`jointTameTest_matching` uses matching of the initial extensions by units. At each outside place these extensions are exactly the two unit functions, so `outside_word_match` applies with the spherical orbital transfer. The finite word lemma then supplies matching of the modified extensions.

`nonempty_signedWordPair` uses the finite Schwartz and unit properties after insertion, together with the continuity and compact support of `signedJointSource`, to get compactly supported continuous tests on the full groups. Normalized split averaging preserves these properties. The ordinary normalization is one and the covering normalization is the covering degree. Split scalar matching identifies the averages with the required common-source tests.

`SignedWordPair.period_eq` rewrites the signed period on any window as `jointMomentScale` times the sum of `periodDifferenceWithoutJordan` and the ordinary Jordan period minus the degree times the covering Jordan period. This follows by adding back the subtracted Jordan terms and using the two function identities of the pair. The equality is exact for each word and window and uses no asymptotic estimate.
