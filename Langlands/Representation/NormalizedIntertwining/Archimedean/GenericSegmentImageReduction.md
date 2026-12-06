# Reduction of the archimedean generic segment image to discrete series data

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReduction`.
It states, for `GL_N(ℝ)` and `GL_N(ℂ)`, the implication

`GenericSegmentImageReductionStatement` :
`TemperedHolomorphyStatement → DiscreteSeriesSegmentDiagramStatement →
SegmentHeadProductIrreducibleStatement → SegmentQuotientExistenceStatement →
RefinedIntertwiningAtPointStatement → GenericSegmentImageStatement`,

all in the namespace `Langlands.NormalizedIntertwining.Archimedean`. The module states the
implication and does not prove it.

The conclusion `GenericSegmentImageStatement` (module `Archimedean.GenericSegmentImage`) is the
set of assertions of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
§I.11, printed p. 640, before the Proposition: for an irreducible unitarizable generic block
`π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]` with discrete series `δ_l`, `v_1 ≥ ⋯ ≥ v_q`, `|v_l| < 1/2`, and a
segment `[a, b]`, `b = a + k`, the longest normalized operator on `π[b] ⊗ ⋯ ⊗ π[a]` is
holomorphic, blocks `J_l` realizing `J(δ_l, v_l + a, v_l + b)` exist, and every value has
irreducible image isomorphic to `J_1 × ⋯ × J_q` for every such family.

The premises are the inputs of the argument of §I.11, printed pp. 641–642, case `m = 1`,
`s = 0`:

- `TemperedHolomorphyStatement` (MW §I.1 (2), printed p. 607): holomorphy of the normalized
  operators of tempered blocks; it applies to the discrete series `δ_l[v_l + a + k − j]` listed
  copy by copy, whose real exponents decrease.
- `DiscreteSeriesSegmentDiagramStatement` (MW Lemma I.8 (ii), printed pp. 633–634, as used in
  §I.10–§I.11): the diagram for the discrete series `δ_l` with the segments
  `(v_l + a + k, …, v_l + a)`, after regrouping the copies factor by factor.
- `SegmentHeadProductIrreducibleStatement` (MW §I.9, Proposition, printed p. 638): the product
  `J_1 × ⋯ × J_q` is irreducible, so the nonzero restricted operator `N_σ(0)` of the diagram is
  injective on it.
- `SegmentQuotientExistenceStatement` (MW §I.5, printed p. 612): blocks realizing the segment
  quotients `J(δ_l, v_l + a, v_l + b)` exist.
- `RefinedIntertwiningAtPointStatement` (MW §I.11, printed p. 641, and §I.2 (5), printed
  p. 609): the operator on copies of `π` is identified, through induction in stages, with the
  operator on the discrete series `δ_l[v_l + a + k − j]`.

Each premise is stated in the modules `Archimedean.TemperedHolomorphy`,
`Archimedean.GenericSegmentInputs` and `Archimedean.RefinedIntertwiningAtPoint`. Mœglin and
Waldspurger prove the Proposition of §I.11 (`SegmentDiagramStatement` in
`Archimedean.SegmentDiagram`) using the assertions before it, so the reduction uses Lemma I.8
for discrete series, `DiscreteSeriesSegmentDiagramStatement`, and not that Proposition. It is
the archimedean counterpart of
`Langlands.NormalizedIntertwining.GenericSegmentImageReductionStatement`, with the existence of
the blocks `J_l` as an additional premise, since the archimedean statement asserts it.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.1 (2), §I.2 (5), §I.5, §I.8, §I.9 and §I.11 (`moeglin-waldspurger-1989-residual-spectrum`,
  PDF page = printed page − 603).
