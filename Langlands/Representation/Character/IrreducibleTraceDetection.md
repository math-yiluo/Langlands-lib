# Irreducible detection of a nonzero trace

Let $A$ be a smooth admissible complex representation of a totally disconnected
locally compact Hausdorff group with Borel Haar measure. If the character of
$A$ is nonzero on a Schwartz–Bruhat test $f$, some irreducible admissible
subquotient of $A$ has nonzero character on the same test. The representation
and its subquotient use the same carrier universe. No finite length hypothesis
is needed.

The proof of `exists_irreducible_subquotient_distribution_ne_zero` is an
induction on the rank of the integrated operator $T=A(f)$, finite by
`Hecke.integratedAction_finiteDimensional_range`. It combines additivity
`distribution_eq_add_of_isShortExact` with the maximal subrepresentation
argument `QuasicuspidalEmbedding.exists_isCoatom_subrepresentation`.

Take $B$ to be `rangeGenerated A T`, the smallest subrepresentation containing
$T(A)$. The operator on $A/B$ vanishes by naturality of the integrated action,
so the trace on $B$ is nonzero. A finite basis of $T(A)$ generates $B$ as a
representation. Hence $B$ has a maximal proper subrepresentation $C$ and the
quotient $B/C$ is irreducible. Admissibility passes to all the subrepresentations
and quotients used here by exactness for compact open fixed vectors.

If the trace on $B/C$ is nonzero we are done. Otherwise the trace on $C$ is
nonzero by additivity. Under the inclusion into $A$, the image of the operator
on $C$ lies in $T(A)$ and is strictly smaller, since $C$ cannot contain all of
$T(A)$. Apply induction to $C$ and compose the resulting subrepresentation
inclusion with $C\hookrightarrow A$ to obtain the asserted subquotient.
