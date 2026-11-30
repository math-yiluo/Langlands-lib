# Arthur's pointwise truncation theorem

`Langlands.Global.ArthurTruncation.arthurTruncation` proves
`ArthurTruncationStatement` on the adelic quotient of a connected reductive
group over a number field. The target is the conjunction of four propositions
in the same universe. Lean constructs the conjunction with these four
theorems in order. [Statement and conventions](ArthurTruncationStatement.md)

1. `truncationFiniteness` gives finite support for each inner truncation sum at
   every adelic point. [Finiteness proof](ArthurTruncationFinitenessProof.md)
2. `truncationSelfAdjoint` gives preservation of measurable, locally bounded,
   left-rational-invariant functions and convergence of the truncated constant
   terms. With a continuous compactly supported test function on the rational
   quotient, both pairing products are integrable and their integrals agree.
   [Pairing proof](ArthurTruncationSelfAdjointProof.md)
3. `truncationProjection` supplies a suitable maximal compact subgroup with
   the stated Iwasawa and positive-torus compatibility properties. For
   sufficiently regular parameters it gives pointwise idempotence and
   constant-term vanishing when a testing weight is positive.
   [Projection proof](ArthurTruncationProjectionProof.md)
4. `truncationCancellation` gives finite support and the full and relative
   cancellation identities, with convergence of the constant term in the
   relative identity. [Cancellation proof](ArthurTruncationCancellationProof.md)

## Sources

- J. Arthur, *An introduction to the trace formula* (2005), §4, p. 24 for the
  choice of compact subgroup, and §13, (13.1) and Propositions 13.1 and 13.3
  including (13.10), pp. 68–69 and 73–74. Registered volume
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
  `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
- J. Arthur, *A trace formula for reductive groups I* (1978), §5, Lemma 5.1,
  pp. 936–937, for the qualitative finiteness conclusion. Registered source
  `arthur-1978-trace-formula-reductive-groups-I`, SHA-256
  `80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`.
