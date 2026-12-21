# The parameter change of §7.5 from the blocks of the short segments

Module `Langlands.Endoscopy.CoTempered.PairShapeChange`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.5 "The inductive case (b)", p. 132, and
Corollary C.5.2.

In the inductive case (b), with `d = 2x + 1` and `m = μ` copies of `ρ₁ ⊠ S₁ ⊠ S_d` in `ψ₀`, the
smaller parameter differs from the larger one by
`Q = (ρ₁(|·|^x ⊕ |·|^{−x}) ⊠ S₁)^{⊕ μ−1}`, and Corollary C.5.2 gives `φ_{π₀} = φ_{π₀'} ⊕ Q`.
The module `InitialShapeSplit` builds the splittings `StarChangeB X Y`
(`Langlands.Endoscopy.CoTempered.StarPacketB`) from this relation, which it takes for every
L-parameter `Q` of shape `(μ − 1) · {(ρ₁, d − 1, 1), (ρ₁, 1 − d, 1)}` (doubled centers, Deligne
length one). This module derives that hypothesis from a single such `Q`, given with its shape
in the form `JacquetSegments.pairs ρ₁ d (μ − 1) 0` in which the derivative of order `μ − 1`
describes the removed segments (`Langlands.Endoscopy.CoTempered.JacquetSegments`).

## Contents

- `JacquetSegments.pairs_zero_eq_replicate l d μ (hμ : 1 < μ)`: the multiset
  `JacquetSegments.pairs l d (μ − 1) 0` (the blocks of `μ − 1` segments of length one starting
  at `(d − 1)/2`, together with their reflections) equals
  `replicate (μ − 1) (l, d − 1, 1) + replicate (μ − 1) (l, 1 − d, 1)`. The hypothesis
  `1 < μ` is needed: `pairs b d k s` is `(k − 1)` short pairs plus one pair of length `s + 1`,
  so at `k = 0` it still contains one pair.
- `isBlockSum_of_pairShape`: if `φπ = φπ' ⊕ Q` (`IsBlockSum`) for one `Q` of shape
  `JacquetSegments.pairs l d (μ − 1) 0` on the base `ρ`, then `φπ = φπ' ⊕ Q'` for every `Q'` of
  shape `(μ − 1) · {(l, d − 1, 1), (l, 1 − d, 1)}` on `ρ`. By the previous item the two shapes
  are equal, so `Q` and `Q'` are simultaneously conjugate (`InitialFamilyShape.simConj` with the
  same base on both sides), and `IsBlockSum.congr` transports the block sum.
- `StarChangeB.nonempty_of_pairShape`: the hypotheses of `StarChangeB.nonempty_of_shapes`, with
  its last hypothesis replaced by `1 < μ` and
  `∃ kQ (Q : LRep … kQ), IsBlockSum X.factors.φπ₀ φπ₀' Q ∧
  InitialFamilyShape X.factors.F X.factors.E Q ρ (JacquetSegments.pairs l d (μ − 1) 0)`,
  give `Nonempty (StarChangeB X Y)`. It applies `StarChangeB.nonempty_of_shapes` with
  `isBlockSum_of_pairShape`.
- `StarChangeB.ofPairShape` (definition): under the same hypotheses, a term of
  `StarChangeB X Y`, chosen by `Classical.choice`; this is the form required by the field
  `StarLiftB.change`. The arguments are those of `StarChangeB.ofShapes` in the same order, with
  `hμ₁ : 1 < μ` after `hμ` and the last argument replaced as above.
