# Comparing two presentations of the row quotients

`rowImageIdentification` proves
[`RowImageIdentificationStatement`](RowImageIdentificationStatement.md),
the quotient identification used in the diagram of AGIKMS §3.4. The key
point is to preserve the specified maps out of each twisted product.

## The equivalence on one row

Write \(X_i\) for the twisted product in row \(i\) and \(p_i:X_i\to L_i\)
for the normalized reversal corestricted to its image. Under the strict
ordering, temperedness, unitarizable quotient and regularity hypotheses,
`langlandsProjectionOrderedRows` gives \(L_i\) as an irreducible head of
\(X_i\). The map \(p_i\) is surjective by `localImageQuot_surjective`.
The given \(q_i:X_i\to J_i\) is also surjective, and `UnitaryRowQuotients`
gives the irreducibility of \(J_i\).

The lemma `uniqueHeadComparison` applies `IsIrreducibleHead.headKernel_eq`
to both surjections. Their kernels equal the head kernel \(K_i\) of \(X_i\).
Thus `headEquivOfSurjective` gives representation equivalences
\[
 a_i:X_i/K_i\longrightarrow J_i,\qquad
 c_i:X_i/K_i\longrightarrow L_i
\]
sending the class of \(x\) to \(q_i(x)\) and \(p_i(x)\), respectively.
Consequently \(b_i=c_i a_i^{-1}\) sends \(q_i(x)\) to \(p_i(x)\).
Every vector of \(J_i\) has the form \(q_i(x)\), so this identity determines
\(b_i\) uniquely. Choosing these equivalences row by row gives the family
in `IdentifiesRowImages`, with uniqueness by function extensionality.

## Induction at an arbitrary outer parameter

Fix any family \(b\) satisfying the row identities. Let \(E_t\) be the
`refinementSourceEquiv` used in both `fromRows` and `rowQuotient`, and
put \(y=E_t^{-1}f\) for a section \(f\) of the flattened induction.
Writing \(I_t\) for `inducedBlockMap`, we get
\[
 I_t(b)\bigl(I_t(q)y\bigr)
   = I_t\bigl((b_i\circ q_i)_i\bigr)y
   = I_t(p)y .
\]
The first equality is `inducedBlockMap_comp`, proved by evaluating sections
at each group element and composing the tensor products of the block maps.
The second uses equality of the row intertwiners, obtained by linear map
extensionality. The two ends are exactly `induceBlocks` applied to
`fromRows` and the value of `rowQuotient`. The parameter \(t\) enters only
through induction and the common change of model, so it needs no regularity
assumption.
