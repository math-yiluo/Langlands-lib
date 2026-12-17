# Images of longest archimedean normalized operators on segments of a generic unitary block

`genericSegmentImage` proves `GenericSegmentImageStatement` (module `GenericSegmentImage`).
[Target statement](GenericSegmentImage.md)

For `F = ℝ` and `F = ℂ` with their parameter systems, let `π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]` be an
irreducible, admissible, unitarizable, generic block of `GL_{n+1}(F)`, with discrete series
`δ_l`, `v_1 ≥ ⋯ ≥ v_q` and `|v_l| < 1/2`. Let `[a, b]` be a segment with `b − a = k ∈ ℕ`, and
let `w` be the longest element of `S_{k+1}`. Then the normalized operator
`N(w, π ⊗ ⋯ ⊗ π, ·)` is holomorphic at `(b, b − 1, …, a)`. Blocks `J_l` realizing the segment
quotients `J(δ_l, v_l + a, v_l + b)` exist. Every value of the operator at that point has an
irreducible image, which is isomorphic to the product `J_1 × ⋯ × J_q`. This is the statement
of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.11,
just before the Proposition, specialized to the archimedean fields.

The proof applies `genericSegmentImageReduction` (module `GenericSegmentImageReductionProof`),
which proves `GenericSegmentImageReductionStatement`, to the Library's proofs of its five
inputs:

- `temperedHolomorphy : TemperedHolomorphyStatement` (module `TemperedHolomorphyProof`):
  holomorphy and nonvanishing of normalized operators for tempered blocks on the closed
  inversion cone, MW §I.1 (2). [Tempered holomorphy](TemperedHolomorphyProof.md)
- `discreteSeriesSegmentDiagram : DiscreteSeriesSegmentDiagramStatement` (module
  `DiscreteSeriesSegmentDiagramProof`): the segment diagram for a discrete series block.
  [Discrete series segment diagram](DiscreteSeriesSegmentDiagramProof.md)
- `segmentHeadProductIrreducible : SegmentHeadProductIrreducibleStatement` (module
  `SegmentHeadProductIrreducibleProof`): irreducibility of products of segment quotients.
  [Products of segment quotients](SegmentHeadProductIrreducibleProof.md)
- `segmentQuotientExistence : SegmentQuotientExistenceStatement` (module
  `SegmentQuotientExistenceProof`): existence of blocks realizing the segment quotients.
  [Segment quotients](SegmentQuotientExistenceProof.md)
- `refinedIntertwiningAtPoint : RefinedIntertwiningAtPointStatement` (module
  `RefinedIntertwiningAtPointProof`): pointwise compatibility of normalized operators with
  induction in stages. [Induction in stages](RefinedIntertwiningAtPointProof.md)

How the five inputs combine is described in the
[reduction](GenericSegmentImageReductionProof.md).
