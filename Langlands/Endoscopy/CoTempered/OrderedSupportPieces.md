# Testing assembled comparisons on the supports of the induction

`OrderedSupportPiecesStatement` gives a criterion for
`OrderedAssembled.Pieces` on a fixed assembled comparison \(J\).
The source and target are smooth representations \(A,X\) of the local
group. The comparison identifies the assembled image of \(A\) with
\(X\) twisted by a character trivial on the identity subgroup. Write
\(R,B\) for the two full intertwining operators on \(A,X\).

For each proof that \(R\) is bijective, `OrderedSupportPieces.Tests`
asks for a coefficient category and an additive linear induction functor
to the finite-length category of the identity subgroup. On the resulting
model it allows either of two tests.

* In the ordinary case it asks for the data and regularity of
  `OrdinaryInduction.Coefficients`. These include nonvanishing and a
  deformation comparing the operators after removal of the extensions.
* In the two-support case it asks for \(B\ne0\), a splitting of the
  tempered restriction, a support \(U\) for the outside involution
  \(\epsilon\) on \(A\), and a permutation \(p\) of the two pieces.
  The first projector must be \(U.p\). Both \(R\) and \(B\) must carry
  the first projector through to the one indexed by \(p(\mathrm{false})\),
  with the projectors for \(B\) obtained by the connected Aubert functor
  and \(J\). Each corresponding block must satisfy `Split.Regular`.

The criterion is derived from `OrdinaryInductionStatement`,
`OrderedSupportActionStatement` and `OrderedPartsStatement`. In the
second case the identity \(U.p+A(\epsilon)U.pA(\epsilon)=1\) identifies
the conjugate of the first projector with its complement. The assembled
action preserves this exchange. The character at \(\epsilon\) occurs on
both sides of the transported identity and cancels. This supplies the
exchange condition on \(X\) used by `OrderedPartsStatement`. The
criterion leaves the operator identities and the deformations as inputs,
as required for specialization to the intertwining maps in AGIKMS
Proposition B.3.2.
