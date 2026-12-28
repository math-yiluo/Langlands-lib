# Testing local columns on simple constituents

This is a derived criterion for the local perverse columns in the
comparison associated with Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 7.7.4. The argument separates a geometric test on
simple sheaves from the choice of a splitting by supports.

For a prime $\ell$ and a functor $J$ from the perverse heart on $Y$ to
that on $U$, `IsLisseExtension J D` asks that the complex $D$ be
isomorphic to the underlying complex of a perverse object $L$ with
`NoBoundary J L` and lisse ordinary cohomology of $J(L)$.

Assume $J$ is additive, the heart on $Y$ has finite biproducts and the
bounded constructible category on $Y$ has binary biproducts. This
property holds at zero and is stable under isomorphism and binary
biproduct. Maps from and to objects killed by $J$ are tested on the two
factors. The restriction followed by ordinary cohomology and transport
to adic sheaves is additive, so the binary sum of two lisse restrictions
has lisse cohomology.

`IsLisseExtension.of_simples` uses length induction in an abelian
category. For an object $K$ whose subobjects all split, test the images
of its simple retracts under an additive functor into the bounded
constructible category. In the induction, keep a retraction from $K$ to
the current object. The first arrow of each short exact sequence splits
because the middle term is a retract of $K$. The two outer terms are
therefore also retracts and the additive functor carries this splitting
to a biproduct decomposition. This proves the test for $K$.

`HasLocalColumns.of_simples` works over $g:Y\to X$ with Noetherian
underlying spaces and finite biproducts in the local heart. Assume a
middle cut on $X$, length induction there, a retract $C$ of an object
with split perverse degrees, a perverse sum for $C$, and a summand with
support label $Z$. Use the regular irreducible quasi-compact locally
Noetherian open $U$ of `HasLocalColumns`, with Noetherian underlying
space, a map to a field spectrum, dimension $d$, generic point over $t$,
heart-preserving restriction and the specified intermediate extension.

For $-k+n=-d$, test $g^*T[-n]$ for each simple retract $T$ of some
perverse degree of $C$ with closed support exactly $Z$. The support
projector forces this equality on simple retracts of each selected
column $B_i$. Splitting passes to the column, so the test gives a
perverse object $K_i$ representing $g^*B_i[-n]$ with the desired
boundary and lissity properties. The identity $-n+(n-i)=-i$ and the
shift comparison for pullback give $K_i[n-i]\simeq g^*(B_i[-i])$.
`HasLocalColumns.of_summands` assembles these objects. The test on the
simple retracts remains a geometric hypothesis.
