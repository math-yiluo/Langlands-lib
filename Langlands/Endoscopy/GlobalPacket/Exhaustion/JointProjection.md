# Packet projection with a joint archimedean test

Arthur, *The Endoscopic Classification of Representations*, §1.5,
pp. 45–46, equations (1.5.3)–(1.5.5) and Theorem 1.5.2, and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §2.5, pp. 34–35, equations (2.5.1)–(2.5.8) and Theorem
2.5.2, select occurrences by a global character. This module derives a
linear form of the finite projection in `OccurrenceModel.Matches` suitable
for a test that varies jointly over the infinite places.

Fix the local trace values $z_p$ at a finite level $S$. For each global
component $s$, `finiteFactor` is the product over $S$ of the packet sums
weighted by the local pairings at $s$. An `InfiniteTuple` chooses one
occurrence at each infinite place, retaining distinct occurrences with the
same label. Write $a_s(i)$ for `infinitePairing`, the product of those local
pairings at the tuple $i$. On a joint trace table $t$, `jointProjection`
applies `projectedTrace` to the function

$$s\longmapsto \left(\sum_i a_s(i)t(i)\right)\mathrm{finiteFactor}(S,z,s).$$

This keeps the multiplicity copies and the inverse character in the
projection. The sums and scalar multiplications give a complex linear map,
continuous because the table space is finite dimensional. For a table of
products `jointProjection_eq` splits the places into infinite and finite
ones and expands the product of the infinite packet sums over all tuples.
It recovers the exact product in `Matches`. A scalar in a chosen infinite
factor is thereby counted once.

`OnProducts` assumes the product identity for a generating set at fixed
finite values. It takes two continuous linear maps on the test space, one
for the joint trace table and one for the weighted contribution after
subtracting the proper terms. `OnProducts.extend` uses equality of continuous
linear maps on the closure of the span to compute the latter from any joint
table in that range. `OnProducts.vanish` gives zero on the trace kernel.
`OnProducts.matching` adds back the proper remainder for either a product
table or a zero table with all local values zero at one infinite place.
In the second case every tuple product has a zero factor.

The construction assumes the specified continuity, the identities on the
separated tests and membership in the closed span. It does not establish
the trace formula, density, or a choice of matching adelic tests.
