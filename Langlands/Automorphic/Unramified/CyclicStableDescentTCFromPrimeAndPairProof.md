# Totally complex stable descent from prime descent and pair multiplicity

`cyclicStableDescentTCFromPrimeAndPair` proves
`CyclicStableDescentTCFromPrimeAndPairStatement.{uF, uE, uV, uW}`.
Totally complex prime stable descent and weak base-change pair multiplicity
are supplied at `.{uF, uE, uV, uW}` and `.{uE, uE, uW, uW}`. The prime
twisted cuspidal obstruction is supplied at `.{uF, uE}` and `.{uE, uE}`.
The conclusion is `CyclicStableDescentTCStatement.{uF, uE, uV, uW}`,
including existence of a cuspidal weak descent and the classification
of all such descents by distinct powers of the norm-kernel character.

The proof applies `cyclicStableDescentTCReduction_of_totallyComplexFiber`
with `cyclicCuspidalFiberTC` over both bases. For the bottom prime step
`K/F`, total complexity ascends from `F` to `K`. The fibre theorem over
`E/K` relates the intermediate descent to its Galois conjugate by a
character trivial on norms. The fibre theorem over `E/F` compares the
final descent with any cuspidal class having the same weak lift.

`HeckeCharacter.cyclicPrimeNormCharacterRestriction` supplies invariance
of the intermediate character and identifies its restriction kernel
when the character has order `[K : F]`. The singleton self-pair count
makes the `[K : F]`-th power trivial so that the prime obstruction
forces stability. `isobaricWeakBaseChangeEquivariance` transports
the lift of the intermediate class under conjugation, and
`cuspidalDeterminantTwistArithmeticComap` transports the actual twist
relation under the same pullback. `isobaricWeakBaseChangeTower` composes
the two singleton weak lifts. `cuspidalWeakBaseChangeNormTwist` shows that
each specified determinant twist still lifts to the upper class.
`cuspidalSpectralAttachmentExistence` and `cuspidalSpectralArithmeticComap`
give the two upper attachments and the transported lower attachment in
degree one. In the final self-pair count, equality of two twisted classes
gives a self-twist by the difference of the exponents, which must be
zero. See the [shared reduction proof](CyclicStableDescentTCReductionProof.md)
for the induction and fibre argument.

The shared proof implements Arthur–Clozel's residue-degree weak transfer
and cyclic fibre comparison, III.1.1 and (1.1), printed p. 199
(PDF p. 213), and III.3.1, p. 201 (PDF p. 215). It uses the prime
existence clause of III.4.2(d), p. 202 (PDF p. 216), and the singleton
self-pair count of III.6.3, p. 217 (PDF p. 231), through the stated
hypotheses. The composite-degree existence step uses a prime step at
the bottom of the tower and the prime form of Clozel–Rajan's Theorem 1
(PDF p. 2) to ensure stability of the intermediate descendant. The
stability obligation is discussed at the end of Clozel–Rajan §2
(PDF p. 7).

## Sources

- Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory
  of the Trace Formula*, Annals of Mathematics Studies 120 (1989).
  `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
- Clozel and Rajan, *Solvable base change*, arXiv:1806.02513v1 (2018).
  `clozel-rajan-2018-solvable-base-change`, SHA-256
  `d63e845fb86bb7dcdb01f72480374894161ebc289ab52eee1b7e97d84d1d2b4d`.
