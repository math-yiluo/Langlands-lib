# The discrete case of the twisted trace Paley–Wiener theorem on Levi products of GL_n

## Statement

`twistedLeviDiscretePaleyWiener` proves
`TwistedLeviDiscretePaleyWienerStatement.{u',v',z'}` from
`Langlands.BaseChange.TwistedLeviPaleyWienerStatements`, with all three universe
parameters free and no further hypotheses. Here `u'` is the universe of the
base field `F`, `v'` that of the cyclic extension `E` and `z'` that of the
representation spaces.

Let `F` be a nonarchimedean local field of characteristic zero, `E/F` a cyclic
extension, and `σ` the entrywise automorphism of a standard block Levi product
`M_B` of `GL_n(E)` with a Haar measure `μ`. Take a linear functional on the
twisted distributions of `M_B` that is compactly dominated
(`IsCompactlyDominatedFunctional`), regular on σ-induced families
(`IsLeviSigmaInducedRegularFunctional`) and zero on the proper twisted induction
span `leviProperInducedSpan σ B μ`. Then it is a twisted trace functional
(`IsTwistedTraceFunctional`): one Schwartz–Bruhat test on `M_B` realizes it on
every irreducible admissible σ-pair of `M_B` with carrier in `Type z'`. This is
the discrete step of Rogawski (1988): Proposition 9.1, the finiteness of
Proposition 10.1, and the first paragraph of the proof of Proposition 11.2.

## Proof

The theorem is one application of published results.

- `twistedJacquetTraceRealization` (module
  `Langlands.BaseChange.TwistedJacquetTraceRealizationProof`) proves twisted
  Jacquet trace realization on one general linear group,
  `TwistedJacquetTraceRealizationStatement` (Rogawski, Proposition 7.1).
- `twistedLeviJacquetTraceRealizationReduction` (module
  `Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction`) turns it
  into relative Jacquet trace realization on Levi products,
  `TwistedLeviJacquetTraceRealizationStatement`.
- `twistedLeviAssociatedInduction` (module
  `Langlands.BaseChange.TwistedLeviAssociatedInductionProof`) proves the
  associated-Levi induction identity `TwistedLeviAssociatedInductionStatement`
  (Rogawski, proof of Lemma 8.2). `twistedLeviJacquetMackeyReduction` (module
  `Langlands.BaseChange.TwistedLeviJacquetMackeyReduction`) takes it at two
  carrier universes: at `z'`, and at `max v' z'`, the universe of the relative
  induced representation spaces. From these two instances it gives the Mackey
  relations of the descent operators, `TwistedLeviJacquetMackeyStatement`
  (Rogawski, Lemma 8.2 and §9).
- `twistedLeviDiscretePaleyWienerReduction` (module
  `Langlands.BaseChange.TwistedLeviDiscretePaleyWienerReduction`) proves that
  relative Jacquet trace realization and the Mackey relations together imply
  `TwistedLeviDiscretePaleyWienerStatement`. Its paired Markdown describes the
  argument. A test in a Hecke corner at a fixed compact open level
  interpolates the functional on the irreducible twisted characters with
  discrete support; finitely many orbits of invariant unramified twists cover
  those visible at that level. Subtracting a combination of the descent
  operators applied to this test gives the required test.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*,
  Transactions of the American Mathematical Society 309 (1988), 215–229,
  Proposition 7.1 (printed pp. 219–221), Lemma 8.2 (pp. 222–223),
  Proposition 9.1 (p. 223), Proposition 10.1 (p. 224) and Proposition 11.2
  (pp. 228–229). Source `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
  [Published paper](https://doi.org/10.2307/2001166)
