# Lapid's Proposition 1 for holomorphic families, with Arthur's projection property

`Langlands.Global.localTruncatedEisensteinFamilyUniformInnerProduct` proves
`Langlands.Global.LocalTruncatedEisensteinFamilyUniformInnerProductStatement` (module
`Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsStatement`). For every number field
\(F\), connected reductive \(G\), maximal split torus and generic cocharacter, it gives one
maximal compact subgroup \(K\) of \(G(\mathbb A)\) in good position: Iwasawa decompositions for
the minimal and every standard parabolic, and \(P_0(\mathbb A) \cap K\) commuting with the
positive torus of every Siegel setup. For this \(K\) and all reflection data three statements
hold.

1. For sufficiently regular \(T\), the norm-one and full-quotient truncation operators with
   respect to \(K\) extend to orthogonal projections on \(L^2\) (Arthur 2005, Proposition 13.1
   and the paragraph after its proof).
2. Lapid's Proposition 1 (formula (2)) holds for holomorphic families \(E\), \(E'\) of
   Eisenstein series induced from square-integrable forms, on a compact set of pairs of full
   imaginary parameters \((i e(x_1), i e'(x_2))\) in \(i\mathfrak a_P^* \times i\mathfrak
   a_{P'}^*\) with equal central components, where \(i e(x_1)\) lies in \(D_E \cap D_M\) and
   \(i e'(x_2)\) in \(D_{E'} \cap D_{M'}\). Here \(D_E\), \(D_{E'}\) are the domains of
   holomorphy of the Eisenstein combinations and \(D_M\), \(D_{M'}\) those of the coefficients
   in the expansions of the intertwined inducing vectors. Beyond a common cone threshold both
   truncations are square integrable at every pair, and
   \(|J(T) - M(T)| \le B e^{-\delta \sum_j \tau_j}\) holds, with common constants
   \(\delta > 0\) and \(B\), at every pair at which all denominators of the main term \(M(T)\)
   are nonzero.
3. For a compact set \(C\) of coordinates with \(i e(x) \in D_E\) for all \(x \in C\), and every
   sufficiently regular \(T\), the map \((x, q) \mapsto \Lambda^T E(i e(x))(q)\) is almost
   everywhere strongly measurable for the product of Lebesgue measure on \(C\) and the quotient
   measure on \(G(F) \backslash G(\mathbb A)^1\). Each \(\Lambda^T E(i e(x))\) is square
   integrable there, and its squared \(L^2\) norm has a bound uniform in \(x \in C\).

## Proof

The Lean proof is one application of the reduction
`localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` (module
`Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction`) to the Library theorem
`localTruncatedEisensteinFamilyUniformAsymptotics` (module
`Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof`), which proves
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, that is, statements 2 and 3 for one
maximal compact \(K\) in good position.

The reduction takes the subgroup \(K\), its four properties and statements 2 and 3 from that
theorem. Statement 1 holds for every compact \(K\) with \(P_0(\mathbb A) K = G(\mathbb A)\): the
reduction obtains it from `exists_isOrthogonalL2Extension_of_isIwasawaCompact`, whose proof
combines the Library theorems `iwasawaTruncationIdempotent` (idempotence of the truncation
operator) and `truncationSelfAdjoint` (its pairing identity, Arthur 2005, Proposition 13.1(c)).

[Reduction and its proof](AdelicTruncatedEisensteinUniformAsymptoticsReduction.md) ·
[Statements 2 and 3](AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof.md)

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  *On Certain L-Functions*, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`: Proposition 1 and formula (2),
  §3, p. 313.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic Analysis, the Trace Formula,
  and Shimura Varieties*, Clay Math. Proc. 4 (2005), pp. 1–263, in
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`: §13, Proposition 13.1 and the
  paragraph after its proof, pp. 68–69, for the projection property.
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. 114 (1981), 1–74, registered as
  `arthur-1981-trace-formula-invariant-form`, §1, p. 9: the four conditions on \(K\) are the
  properties of a maximal compact subgroup admissible relative to \(M_0\) that the proof uses.
