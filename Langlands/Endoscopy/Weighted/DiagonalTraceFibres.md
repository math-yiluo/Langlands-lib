# Fine trace sums indexed by additive characters

Fix a finite lift, a cut with centers and a Levi index. Let $K$ be the kernel of the global degree map. We reindex the sums of `DiagonalTwistSum` and `DiagonalNodeTwists` by characters of $K$. This makes the index the same kind of character one evaluates on a class invariant.

For an additive character $ψ$ of $K$ with complex values, `characterTrace` sums over the refined elliptic parameters whose `refinedCharacter` is $ψ$. The summand is the given fine value multiplied by $q^{d(r-r')}$, with $r$ the cardinality of the root set at the cut and $r'$ the cardinality at the resulting node. The subtraction is in the natural numbers. `characterTrace_coarse` identifies the value at `coarseCharacter` of a twist with `twistSum` for that twist.

At an eligible induced node, `nodeRefinedCharacter` takes the inverse of `nodeIndexCharacter` and regards it as an additive character. `nodeCharacterTrace` sums over the corresponding fibre, using the parent and child root counts in the same exponent and evaluating the common table on the child. `nodeCharacterTrace_node` gives `nodeTwistSum` at the character of each central twist.

Both identifications follow by retaining the same parameters. The passage from unit-valued characters to `AddChar` is injective by evaluation on underlying elements and injectivity of the unit coercion. Inversion cancels pointwise. In the original datum one first cancels the common character of the inverse inducing point. These arguments also prove injectivity of the two maps from twists to characters since the maps into the respective character ranges are equivalences. The resulting equivalences of the indexing subtypes preserve the summands by definition. No assertion that every character occurs is needed.
