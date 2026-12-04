# Separating block-permutation words by weighted central scalars

For words `e`, permutations of `m` labels, `geometricWordScalar α β w e` is the
product over positions `i` of `(α β ^ e(i)) ^ w(i)`. `fullWordWeight m` gives
position `i` the weight `(m + 1) ^ i`. `singletonWordWeight m k` uses the same
weights except that it is zero at the adjacent pair `k, k + 1`.

For `α ≠ 0` and `0 < β < 1`, equality of these products is equality of the
weighted label sums (`geometricWordScalar_eq_iff`). Base `m + 1` digits are
unique (`SegmentFullJacquet.digits_sum_injective`). So the full weights separate
all words (`geometricWordScalar_fullWordWeight_injective`). The singleton
weights separate words up to the transposition `s_k` of the pair
(`geometricWordScalar_singletonWordWeight_eq`), and do not see that
transposition (`geometricWordScalar_singletonWordWeight_swap`).

`exists_word_separation_of_blockScalars` packages these facts for central
elements `zC i` of a group acting on the representation attached to each word
`e` by `α β ^ e(i)`. The products `centralWordTest zC w` are central. With the
full weights they act on the word `e` by an injective function of `e`. With the
singleton weights they act by a function of `e` that is invariant under `s_k`
and separates words up to `s_k`.
