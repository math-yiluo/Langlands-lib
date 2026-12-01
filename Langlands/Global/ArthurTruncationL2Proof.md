# Arthur truncation as an orthogonal projection on L²

`Langlands.Global.ArthurTruncation.truncationOrthogonalProjection` proves
[`TruncationOrthogonalProjectionStatement`](ArthurTruncationL2Statement.md), the extension of
Arthur's truncation `Λ^T` to an orthogonal projection stated in the paragraph after the proof
of Arthur 2005, Proposition 13.1.

The data are a connected reductive group `G` over a number field `F`, a maximal split torus
`i : T → G` and a generic cocharacter `ν`. For these the theorem gives one subgroup `K` of
`G(𝔸_F)` with the following properties.

- `K` is a compact Iwasawa subgroup for the minimal standard parabolic `P_0`, so
  `P_0(𝔸) K = G(𝔸)`.
- `K` is maximal compact (`IsMaximalCompactSubgroup`).
- `K` is compatible with the positive torus of every algebraic Siegel setup for `T`, `i` and
  `ν` (`AdelicSiegelFactors.IsPositiveTorusCompatible`).
- For every reflection datum `D` and every witness `hρ` that real character restriction for
  `P_0` is bijective, there is a real `C` with the following property. Let `Tp` be a truncation
  parameter (Arthur's `T`) with `β(Tp) > C` for every simple relative root `β`. Then the
  pointwise truncation at `Tp`
  admits an orthogonal projection extension (`IsOrthogonalL2Extension`) on two spaces:
  - on `L²(G(F) \ G(𝔸_F)¹)` for `normOneRationalQuotientHaarMeasure F G`, with operator
    `normOneTruncation`;
  - on `L²(G(F) \ G(𝔸_F))` for `rationalQuotientHaarMeasure F G`, with operator `truncation`.

`IsOrthogonalL2Extension` asks for a continuous linear star projection on the `L²` space. For
every measurable square-integrable function bounded on compact sets, its image must agree almost
everywhere with the pointwise truncation of the function pulled back to the group and evaluated
at `q.out`.

## Implemented proof

The proof is one application of two theorems from other modules.

- `truncationProjection`, in
  [ArthurTruncationProjectionProof](ArthurTruncationProjectionProof.md), proves
  [`TruncationProjectionStatement`](ArthurTruncationStatement.md) (Arthur 2005, Proposition
  13.1(a),(b)). It gives a subgroup `K` with the same Iwasawa, maximality and positive-torus
  compatibility clauses. For every `D` and `hρ` this `K` satisfies `IsTruncationIdempotent`:
  pointwise vanishing of constant terms and `Λ^T Λ^T φ = Λ^T φ` for measurable, locally
  bounded, left `G(F)`-invariant `φ` above a threshold.
- `truncationOrthogonalProjection_of_projection`, in
  [ArthurTruncationL2Reduction](ArthurTruncationL2Reduction.md), proves
  `TruncationProjectionStatement → TruncationOrthogonalProjectionStatement`. It keeps `K` and
  its three clauses. Its threshold is the maximum of the idempotence threshold and the pairing
  threshold of `truncationSelfAdjoint`
  ([ArthurTruncationSelfAdjointProof](ArthurTruncationSelfAdjointProof.md), Arthur 2005,
  Proposition 13.1(c)). Above that threshold, the Hilbert-space criterion of
  [ArthurTruncationL2Criterion](ArthurTruncationL2Criterion.md), transferred to the quotients by
  [ArthurTruncationL2Quotient](ArthurTruncationL2Quotient.md), gives both extensions.

The theorem is `truncationOrthogonalProjection_of_projection truncationProjection`.

## Sources

- J. Arthur, *An introduction to the trace formula* (2005), in
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, §13, Proposition 13.1 and the
  paragraph after its proof, printed pp. 68–69 (PDF pp. 80–81). That paragraph deduces the
  orthogonal projection from idempotence (ii) and the pairing (iii).
- J. Arthur, *A trace formula for reductive groups II* (1980),
  `arthur-1980-trace-formula-reductive-groups-II`, §1, Remark after Lemma 1.3, printed p. 92
  (PDF p. 7), for the norm-one projection.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*
  (2011), `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, §2, printed pp. 311–312
  (PDF pp. 320–321), for the full-adelic operator.
