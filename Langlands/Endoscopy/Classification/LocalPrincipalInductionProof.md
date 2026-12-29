# Induction from matching constant terms

`PacketTable.GLComparison.principalInduction` proves `InductionStatement`.
This is the induction step in the principal comparison of Xu, Appendix A,
written for the tests and Levi embeddings of `LocalPrincipalData`.

Fix a reflection-stable cut, a virtual character and a matching pair of
ambient tests. By `Presents`, the tests match on all ambient rows.
`MatchesConstants` gives matching Levi tests simultaneously for every
embedding in the Weyl sum. Use the twisted constant term as the source
test and the ordinary constant term for the projected label of each
embedding as its target test.

`CutTrace` identifies the unsigned cut term with the twisted Jacquet
distribution on that source test. The assumed Jacquet comparison turns
this value into a sum of ordinary Jacquet distributions. The first
clause of `PrincipalCuts.signs` places each projected label in the
standard set. Expand `Ordinary.jacSum` and `Ordinary.termSum` over the
support of the virtual character. `OrdinaryTrace` then identifies each
summand with the required induced term. The sum retains all embeddings,
including those with the same projected label.
