# Conjugation of relative torus restrictions

`RootFunctionFamily.IsFixedOnRestrictedCharacters` compares values at split
characters `a` and `a'` and conjugate rational points. It applies when a
character of the containing torus over the intermediate field and its
conjugate restrict to `n • a` and `n • a'` for the same positive integer `n`.

`torusRelativeRestrictedRootFunctionFamily_galois_eq` considers a split upper family whose restriction to a normal intermediate field satisfies this invariance. To compare a value after conjugating the upper family, lift the character and apply the inverse automorphism to obtain a paired character. Extend the corresponding inverse-conjugate point to the upper field. Root membership and the filtration subgroups transport between these two evaluations, since the paired characters preserve every restriction multiplier and rational scalar extension commutes with the coefficient automorphisms. The common positive multiple supplied by character descent allows the intermediate invariance to identify the resulting values.
