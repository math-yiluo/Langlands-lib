# Local terms of a curve automorphism, from one fixed point at a time

Module `Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermPointReductionProof`,
namespace `Langlands.Henniart.Laumon`. It imports the statement module
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTerm`,
`Langlands.Correspondence.Laumon.CurveFixedPoints` and
`Langlands.Correspondence.Laumon.LocalTermDecomposition`.
[Lean source](CurveAutomorphismGraphLocalTermPointReductionProof.lean)

It proves

- `curveAutomorphismGraphLocalTermPointReduction :
  CurveAutomorphismGraphLocalTermPointReductionStatement.{u}`,

that is, `CurveAutomorphismGraphPointLocalTermStatement` (the local term on a part of the fixed
locus with a single point) implies `CurveAutomorphismGraphLocalTermStatement` (of
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm`, the local term on any open and
closed part proper over `k`), in the same universe `u`.

## Mathematical content

Let `B` be an open and closed part of the fixed locus of `σ ≠ 1`, proper over `k`. Its points are
fixed points of `σ` of nonzero multiplicity, of which there are finitely many, all closed. So `B` is the disjoint union of its finitely many one-point open and
closed subschemes `B_b`, the local term on `B` is the sum of the local terms on the `B_b`, and the
local ring of `B_b` at its point is the local ring `𝒪_{B,b}`. The one-point statement applied to
each `B_b` then gives `Σ_b length 𝒪_{B,b}`.

## Proof

Fix the data of `CurveAutomorphismGraphLocalTermStatement`: `ℓ`, `k`, `C`, `σ : C ≅ C` with
`σ.hom ≠ 𝟙 C`, a presentation `F` of the fixed locus of the graph correspondence, and
`j : B ⟶ F.F` with `B` quasi-compact and proper over `k` and `j.left` an open and a closed
immersion. Then `σ.hom.left ≫ C.hom = C.hom` (`Over.w`) and `σ.hom.left ≠ 𝟙 C.left`
(`left_ne_id_of_ne_id`).

1. *The fixed locus.* The underlying morphism of `F.ι` is a closed immersion
   (`isClosedImmersion_left_of_isLimit`, applied to the equalizer `F.isLimit` of `𝟙 C` and
   `σ.hom`), so `F.F` is proper over `k`: its structure morphism is `F.ι.left ≫ C.hom`
   (`Over.w F.ι`), a closed immersion followed by a proper morphism.
2. *The points of `B`.* The map `b ↦ F.ι.left (j.left b)` is a closed embedding, and by
   `mem_range_iff_fixedPointMultiplicity_ne_zero σ.hom F.ι F.w F.isLimit` each `F.ι.left (j.left b)`
   is a fixed point of `σ.hom.left` of nonzero multiplicity. These form a finite set
   (`finite_setOf_fixedPointMultiplicity_ne_zero σ.hom hσ`), so the underlying space of `B`
   is finite. Each such point is closed in `C`
   (`isClosed_of_fixedPointMultiplicity_ne_zero C.hom σ.hom.left`), so each point of `B` is
   closed, by the closed embedding. A finite T1 space is discrete (Mathlib's instance
   `Finite.instDiscreteTopology`).
3. *Decomposition.* `localTerm_eq_sum_localTerm_singletonOpens`
   (`Langlands.Correspondence.Laumon.LocalTermDecomposition`), with `X = F.F` and the trace class
   as `α`, writes the local term along `j` as the sum over the points `b` of `B` of the local terms
   along `openSubOverι B (singletonOpens b) ≫ j`. Mathlib's `finsum_eq_sum_of_fintype` and
   `Nat.cast_sum` turn the right-hand side of the target into the corresponding finite sum of
   casts, and the sums are compared term by term.
4. *Each point.* The scheme `openSubOver B (singletonOpens b)` is quasi-compact and proper over
   `k`, `openSubOverι B (singletonOpens b) ≫ j` is an open and closed immersion, and every point
   of that scheme equals `singletonOpensPoint b` (`eq_singletonOpensPoint`). So the hypothesis
   `CurveAutomorphismGraphPointLocalTermStatement` rewrites the local term along it as the
   length of its local ring at `singletonOpensPoint b`.
5. *Lengths.* `length_stalk_eq_fixedPointMultiplicity` (with the closed immersion `F.ι.left`),
   applied once to the open immersion `(openSubOverι B (singletonOpens b) ≫ j).left` at
   `singletonOpensPoint b` and once to `j.left` at `b`, identifies both lengths with the
   fixed-point multiplicity of `σ.hom.left` at the same point `F.ι.left (j.left b)`, so they are
   equal, and so are their `ENat.toNat` casts to `End 𝟙_`.

## Assumptions

`#print axioms curveAutomorphismGraphLocalTermPointReduction` lists only `propext`,
`Classical.choice` and `Quot.sound`.
