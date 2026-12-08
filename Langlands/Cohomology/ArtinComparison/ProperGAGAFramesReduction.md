# Algebraic frame atlases from proper GAGA for locally free modules

Module `Langlands.Cohomology.ArtinComparison.ProperGAGAFramesReduction`, namespace
`Langlands.Cohomology.ArtinComparison`.

## Main declarations

`ProperAnalyticAlgebraFrameAtlasReductionStatement` is the proposition

```text
ProperAnalyticLocallyFreeAlgebraizationStatement → ProperAnalyticAlgebraFrameAtlasStatement
```

and the theorem `properAnalyticAlgebraFrameAtlasReduction` proves it.

- The hypothesis `ProperAnalyticLocallyFreeAlgebraizationStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraization`) says that on a
  smooth proper complex scheme `R`, every finite locally free module `M` over
  `complexHolomorphicRings R` is isomorphic to `(complexModuleAnalytification R).obj F` for
  some `F : R.left.Modules` of finite presentation.
- The conclusion `ProperAnalyticAlgebraFrameAtlasStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProperGAGAFrames`) says that on a smooth proper complex
  scheme `R`, every `s : complexHolomorphicSheaf R ⟶ A` with
  `IsFiniteLocallyFreeAnalyticAlgebra s` has an `AlgebraicFrameAtlas s`.

The hypothesis stays a hypothesis: this module does not prove it, and so does not by itself
prove `ProperAnalyticAlgebraFrameAtlasStatement`. The other input of the argument, descent of
local freeness along analytification, enters as the theorem `analyticLocallyFreeDescent` of
`Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescentProof`, which proves
`AnalyticLocallyFreeDescentStatement`.

## Proof

Assume the hypothesis. Let `R` be smooth and proper over `Spec ℂ` and let `s` satisfy
`IsFiniteLocallyFreeAnalyticAlgebra s`.

1. By `isFiniteLocallyFreeAnalyticAlgebra_iff_module`, the underlying module
   `analyticAlgebraModule s` satisfies `IsFiniteLocallyFreeModule`.
2. The hypothesis gives `F : R.left.Modules` of finite presentation and an isomorphism
   `e : (complexModuleAnalytification R).obj F ≅ analyticAlgebraModule s`.
3. Transporting local freeness along `e.symm` (`IsFiniteLocallyFreeModule.of_iso`) shows that
   the analytification of `F` is finite locally free. Since `R` is smooth over `ℂ`,
   `analyticLocallyFreeDescent` makes `F` finite locally free.
4. `nonempty_algebraicFrameAtlas_of_finiteLocallyFree` turns `e` and the local freeness of
   `F` into an `AlgebraicFrameAtlas s`. It chooses affine trivializations of `F` at every
   point and applies `algebraicFrameAtlas_of_analytification`, which transports the free
   generators through `e` to analytic frames and takes the regular transition matrices of
   the algebraic trivializations.

The multiplication of `A` plays no role: only the module `analyticAlgebraModule s` is used.

## Relation to the source

The argument is the derivation recorded in the Markdown of
`Langlands.Cohomology.ArtinComparison.ProperGAGAFrames`. A. Grothendieck et al., *Revêtements
étales et groupe fondamental* (SGA 1), Exposé XII, recomposed edition arXiv:math/0206203v2
(literature ID `sga1-arxiv-math-0206203v2`, SHA-256
`8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`; printed page `p` of
Exposé XII is PDF page `p + 16`).

- Théorème 4.4 (printed p. 249, PDF p. 265), with part 2) of its proof (printed p. 250, PDF
  p. 266), shows that on a proper complex scheme every coherent analytic module is the
  analytification of a coherent algebraic module. Restricted to finite locally free
  holomorphic modules on smooth proper schemes, this is the hypothesis of the implication.
- In the source derivation, the algebraic module found this way is locally free because
  `O_{X,y} → O_{X^an,x}` is faithfully flat at closed points (Théorème et définition 1.1,
  printed pp. 239–240, and the proof of Proposition 1.3.1, printed pp. 241–242). The Lean proof
  uses the Library theorem `analyticLocallyFreeDescent` for this step instead. Its Markdown
  describes its matrix and Schur complement proof and the source of the statement.
- The final step, from local trivializations of `F` to an algebraic frame atlas, is the
  transport of frames in `Langlands.Cohomology.ArtinComparison.AnalyticFrameTransport` and
  `Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules`.
