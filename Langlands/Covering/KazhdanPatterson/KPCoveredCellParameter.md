# Identifying a genuine principal series by a covered cell exponent

`kpCellCentralTuple` evaluates the central character of a genuine inducing datum on the covered cell coordinates associated with an element $ϖ$. The coordinates are power lifts of diagonal matrices with $ϖ$ in a single position. In the results on power values and identification, $ϖ$ has additive order one and the degree $n$ is odd. The field comparison from the linear $p$-adic model is a bicontinuous field isomorphism.

Suppose an irreducible admissible genuine representation $X$ has a covered cell exponent $z$. Suppose $Q$ is a canonical tame datum satisfying `IsKPTameTupleSeries` for $z$ and its principal series is irreducible. Under normalized integral splitting, tame degree, the specified diagonal cocycle formula, and $\gcd(n,(r+1)(1+2c)-1)=1$, `kpCoveredCellEquiv` gives an equivalence of $X$ with that principal series. There is no condition that entries of $z$ be distinct.

## Proof

`exists_kpCoveredCellEmbedding` gives an embedding of $X$ into the principal series of a datum $P$ with central tuple $z$ and a nonzero cell-level torus fixed vector. On a central element of the integral lift the vector is both fixed and scaled by the central character. This gives `kpCellCentralCharacter_integral`.

`kpCellCentralCharacter_power` identifies the restriction of the central character to diagonal powers. Decompose each entry as a uniformizer power times an integral unit. The units contribute one by the fixed vector argument and the normalized splitting. On each uniformizer axis the power section agrees with the covered cell coordinate by oddness, so the remaining value is the product of the corresponding powers of $z_i$. This is the product of the transported unramified characters.

For `kpCellCentralCharacter_eq`, every central element lies in the maximal commutative subgroup of $Q$. By the tame generation argument of `KPTameTupleCharacter` it is a product of a coefficient, a power section and a lift of integral units. The last factor is central because the others are. On it the two characters are trivial, for $P$ by the fixed vector argument and for $Q$ by canonicity. They agree on coefficients by genuineness and on power sections by the tuple computation. The resulting equality of central characters identifies the principal series by `KPPrincipalSeriesCharacter.nonempty_principalSeries_iso`. The original embedding is then surjective by irreducibility of the target.
