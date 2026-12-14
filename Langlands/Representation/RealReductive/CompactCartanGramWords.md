# Spanning by raising words

`raisingSpan` takes the span of all ordered products of the chosen positive root operators applied to a vector. Each operator is multiplied by the same complex scalar. For a compact Cartan, a positive system and a family as in `IsGramRootFamily`, `weight` places each such vector in the weight space shifted by the sum of the letters.

Suppose the vector is a cyclic lowest weight vector and the scalar is nonzero. The span contains the vector and is closed under each positive root operator by prefixing a letter and undoing the scalar. Applying the full Lie algebra to the lowest vector stays in the span by root decomposition. Negative root spaces kill it, the Cartan acts by scalars, and the positive root spaces are lines. Commuting an arbitrary Lie algebra element past the first letter now gives stability by induction on word length. Thus `raisingSpan_eq_top` follows by cyclicity.

For `span_weightWords`, add the span of words of total $\delta$ to the sum of all weight spaces other than the desired one. The result contains every word, hence is the entire module. Independence of the weight spaces forces every vector in the desired space to belong to the indicated span. This internal spanning result supplies the sections for the signature calculation.
