# An exhaustive admissible tower for fixed embeddings

This construction implements the choice of tower in T. Kaletha, *Global
rigid inner forms and multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.3, p. 29, (3.8)–(3.9). It gives a criterion for a prescribed family of
embeddings to occur in such a tower.

By `coversQuotients_iff`, an [admissible tower](Admissible.md) exists for
these lifts exactly when every finite Galois quotient is covered by the
images of their decomposition homomorphisms. Necessity follows by projecting
the covering at a large enough stage. For sufficiency, first apply the
[finite enlargement argument](Enlargement.md) to obtain an admissible
index above any given index.

`Index.countable` proves that the collection of indices is countable.
Finite places form a countable union of finite sets, since every prime
contains its positive absolute norm. There are only finitely many infinite
places. The number field is countable by finite dimension over $\mathbb Q$,
and its algebraic closure is countable by the cardinality bound for algebraic
extensions. For each index choose a primitive element of the fixed field.
The element determines this field and hence the open normal subgroup by
Galois correspondence. Together with the positive exponent and the finite
set of places, this gives an injection into a countable set.

Enumerate the indices by $e_n$. At stage zero choose an admissible index
above $e_0$. At each successor choose a common upper bound of the preceding
stage and $e_{n+1}$ by `Index.common`, then enlarge its set of places to
obtain an admissible index. The sequence increases and its $n$-th stage
dominates $e_n$, so it is exhaustive. `CoversQuotients.tower` selects such a
sequence and `admissible_tower` verifies its arithmetic conditions. The
existence of embeddings with the covering property is a separate question.
