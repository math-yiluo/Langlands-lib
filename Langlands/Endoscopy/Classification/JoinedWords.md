# Words for induction in stages

This internal calculation uses the joined presentation of `JoinedPresentation` and the signed permutation group of `NormalizerGroup`. Fix an outer presentation $q$, an inner presentation $n$ of its residual key and agreement of good type on the inner GL blocks.

`joinWeyl` concatenates the two flip vectors and takes the permutation acting separately on the two parts of the list. Each permuted block keeps its label. Checking both the permutation and its inverse on each part gives `joinWeyl_mul`, with the inverse permutation acting on the second flip vector in the product law.

For a word $z$ of $n$ and a signed permutation $w$ of $q$, `joinWord` retains the base representative of $z$ and uses the combined signed permutation. In the normalizer, `joinWord_product` factors this word into the inner word with trivial outer action and the outer action with trivial inner word. This follows from the multiplication formula and the zero base component of the second factor.

`component_joinWord` identifies its ambient representative with the representative of the word for $q$ having signed permutation $w$ and residual representative $n.\mathrm{component}(z)$. Padding through the two levels agrees with padding through the joined retained places, as seen by expanding the inner padding on coordinate vectors. Reindex the sum of the flipped good positions by the disjoint union of inner and outer positions. The inner terms are padded coordinate vectors and the outer terms are unchanged. Both use the actual first place of each added pair. This proves equality before quotienting. The formulas `component_inner` and `component_outer` specialize to the two factors.
