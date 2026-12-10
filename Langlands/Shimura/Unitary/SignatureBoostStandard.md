# Boost coordinates for the standard signature form

`signatureSplitFinEquiv` orders the two index sets
\(\operatorname{Fin}(\min(n,r))\) and
\(\operatorname{Fin}(n-\min(n,r))\) inside \(\operatorname{Fin}(n)\).
The reindexing sends the split form to `signatureMatrix n r`. This
includes the cases of an empty block and of \(r\ge n\).

`signatureSplitUnitaryEquiv` restricts the induced reindexing of matrix
units to an isomorphism of topological groups. Its membership proof uses
the equivalence between \(g^*Jg=J\) and
\(g\,(Jg^*J)=1\) for the standard signature adjoint. Reindexing commutes
with conjugate transpose and transports matrix multiplication. Composing
this isomorphism with the boost chart gives
`signatureBoostStandardTrivialization` and the entrywise description of
its underlying matrix.
