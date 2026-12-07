# Reduction of the archimedean segment realization to the uniqueness of real parameters

## Statement

`Langlands.NormalizedIntertwining.Archimedean.SegmentRealizationReductionStatement` is the
implication

```lean
Langlands.Archimedean.RealLanglandsQuotientUniqueStatement.{0} → SegmentRealizationStatement
```

This module states the implication and does not prove it.

- The conclusion `SegmentRealizationStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs`) is the
  realization of Mœglin–Waldspurger, §I.8, p. 633, and §I.11, p. 640, for `GL_N(ℝ)` and
  `GL_N(ℂ)`. Let `π_i` be irreducible admissible blocks. Let `J_i` be blocks isomorphic to the
  image of a regular value of the normalized reversal `N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)`,
  `b_i = k_i / 2`. Then, for every additive character `ψ_c` and every `w' ∈ S_r`, two things
  hold. First, the family `t ↦ N(w, w'π', w'λ'(t))` is holomorphic at every `t ∈ ℂ^m`. Second,
  there are injective maps of `(𝔤, K)`-modules `E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, given
  by one map on the compact charts, whose image is the image of every regular value of that
  family.
- The hypothesis `RealLanglandsQuotientUniqueStatement` (module
  `Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueStatement`), at the universe
  `Type`, is the uniqueness half of the Langlands classification of `GL_n(ℝ)`. Take two lists
  of real blocks in Langlands order, of total rank `n` and with positive weights on the
  induced blocks. Suppose that their standard modules have nonzero `(𝔤, K)`-intertwiners
  (`IsRealStandardIntertwiner`), from their `O(n)`-finite functions into one irreducible
  admissible `(𝔤𝔩_n(ℝ), O(n))`-module. Then the lists are permutations of each other. The
  universe `Type` is the universe of the space `b.KFinite` of `K`-finite functions of a block
  `b`. On these spaces the hypotheses of that statement are those of
  `IsRealLanglandsParameter`.

## Origin of the implication

`SegmentRealizationStatement` asks that the image of `E(t)` be the image of every regular
value of the restricted family. A value comes from a normalized presentation
(`IsNormalizedPresentation`). Such a presentation uses some Langlands parameters `ds` of the
blocks and the normalizing factor `r(σ, π, s)` built from the pair factors of `ds`
(MW, §I.1, p. 607). Two normalized presentations have the same cleared numerators, and
therefore the same values, when their normalizing factors agree. The factors agree when the
parameters of each block are unique up to order, because the pair `L`- and `ε`-factors of
the archimedean parameter systems do not depend on the order of the blocks
(`realPairLFactor_perm`, `realPairEpsilon_perm`, `complexPairLFactor_perm`,
`complexPairEpsilon_perm`).

Over `ℂ` this uniqueness is Knapp's Theorem 4 (c), p. 405 (due to Želobenko and Naimark).
The Library proves it as `complexLanglandsParameter_perm`. Over `ℝ` it is Knapp's Theorem 1
(c), p. 400, which is the hypothesis. The other parts of the realization are the segment
presentations, induction in stages and exactness of induction (MW, §I.8, p. 633). They use
only the hypotheses of `SegmentRealizationFor`; parameter uniqueness enters only through the
normalizing factors.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  (4) 22 (1989), 605–674: §I.1, printed p. 607, for the normalized operators; §I.8, printed
  pp. 633–634, and §I.11, printed p. 640, for the realization. Retained source
  `moeglin-waldspurger-1989-residual-spectrum` (PDF page = printed page − 603).
- A. W. Knapp, *Local Langlands correspondence: the archimedean case*, Proc. Sympos. Pure Math.
  55, Part 2 (1994), 393–410: Theorem 1 (a), (c), printed p. 400, for the uniqueness of the
  Langlands quotient data of `GL_n(ℝ)`, and Theorem 4 (a), (c), printed p. 405, for
  `GL_n(ℂ)`. Retained source `knapp-1994-archimedean-llc` (PDF page = printed page + 10).
