# The Euler operator on compact relative chains

For a compact jet $J$ and a parameter $a$ in the enveloping algebra,
`CompactJet.euler` acts on chains of positive degree $n+1$ by
$$
E(a)=\partial I(a)+I(a)\partial,
$$
where $I$ is `CompactJet.insertion`. This is an internal construction
for the exactness argument in the compact relative complex.

* `euler_lie` gives $E(a)X=XE(a)-E(\iota(X)a)$. This follows from
the insertion identity since the boundary intertwines the Lie actions.
* `euler_one_symbol` computes $E(1)$ on a generating symbol. Insertion
at $1$ kills symbols. Only the Lie terms of the boundary contribute,
and each re-inserts the deleted argument at the front. The sign of this
permutation cancels the boundary sign, giving $n+1$ copies of the symbol.
* `euler_symbol_mod` computes $E(a)$ on these same symbols after applying
any linear map killing the symbols. The answer is the action of a compact
Lie algebra lift of `J.fieldMap a`, followed by the linear map. Indeed,
the bracket and coefficient terms have zero image. Among the Lie terms,
deleting an old argument after insertion cancels its counterpart from
insertion after deletion, since commuting insertion past a Lie action
only contributes another symbol. Deleting the inserted argument leaves
the stated Lie action.
