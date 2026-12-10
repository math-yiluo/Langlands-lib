# Proof of the factorization of the long intertwining integral near an exceptional point

The theorem `Langlands.KazhdanPatterson.kpExceptionalLongIntertwinerFactorization` proves
`Langlands.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationStatement`, the
factorization of the long intertwining integral of Kazhdan and Patterson near an exceptional
point (Kazhdan–Patterson, *Metaplectic forms*, §II.1, p. 110, with the local computation of
§I.2, pp. 62–63).

The proof is a single application of three Library theorems at the same universe `u`:

1. `kpExceptionalLongIntertwinerFactorizationStatement_of_star` (module
   `KPExceptionalLongIntertwinerFactorizationReductionProof`) proves
   `KPExceptionalLongIntertwinerFactorizationReductionStatement`: the factorization in the
   second realization of the sections, `KPExceptionalStarFactorizationStatement`, together
   with the inversion formulas of p. 109, `KPStarInverseTransferStatement`, imply the
   factorization in the first realization.
2. `kpExceptionalStarFactorization` (module `KPExceptionalStarFactorizationProof`) proves
   `KPExceptionalStarFactorizationStatement`.
3. `kpStarInverseTransfer` (module `KPStarInverseTransferProof`) proves
   `KPStarInverseTransferStatement`.

Applying the first theorem to the other two gives the statement. The mathematical content
lies in these three modules; their Markdown pages describe the arguments.
