# Proof of the GL parameter identification

`tensor_trace` separates the two matrix indices in the trace of a tensor presentation. At the norm diagonal, `arthurEntry_diagonal` gives the weights of the Arthur factor. `BlockParameters.String.character_eq` converts the sum over the finite ordinal to the sum over the segment string. The exponent of its \(j\)-th term is \((n-1-2j)/2\), so the twist hypothesis identifies the corresponding character at every Weil and Deligne argument.

Induction on the multiset of blocks adds these formulas, including repeated strings. `badParameter` uses the enumeration and degree in the GL model to realize the sum of the segment parameters. The character criterion of `parameterSum` identifies this same representation as a realization of the associated Arthur pieces.
