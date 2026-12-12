# Finite locally free holomorphic modules on proper complex schemes are algebraic

Module `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationProof`, namespace
`Langlands.Cohomology.ArtinComparison`.

`properAnalyticLocallyFreeAlgebraization` proves `ProperAnalyticLocallyFreeAlgebraizationStatement`.
Let `R` be a scheme
over `Spec ℂ` whose structure morphism is smooth and proper, and let `M` be a finite locally free
sheaf of modules over `complexHolomorphicRings R`, the holomorphic functions on the complex
points of `R`. Then there is an `𝒪_R`-module `F` satisfying `SheafOfModules.IsFinitePresentation`
with `(complexModuleAnalytification R).obj F ≅ M`. This is the existence assertion of SGA 1,
Exposé XII, Théorème 4.4 (printed pp. 249–250), restricted to finite locally free analytic
modules on smooth proper complex schemes. [ProperLocallyFreeAlgebraization](ProperLocallyFreeAlgebraization.md)

## Proof

The proof applies `properAnalyticLocallyFreeAlgebraizationReduction` to proofs of the two
premises of `ProperAnalyticLocallyFreeAlgebraizationReductionStatement`.
[ProperLocallyFreeAlgebraizationReduction](ProperLocallyFreeAlgebraizationReduction.md)

- `properAnalyticLocallyFreeQuotient` proves `ProperAnalyticLocallyFreeQuotientStatement`.
  Every finite locally free `M` as above admits an epimorphism
  `(complexModuleAnalytification R).obj E ⟶ M` from the analytification of a finite locally free
  `𝒪_R`-module `E`. The proof algebraizes the pullback of `M` on a projective modification,
  uses the degree-zero direct-image comparison to identify the analytification of the
  algebraic direct image with `M`, and descends finite local freeness to that direct image.
  [ProperLocallyFreeQuotientProof](ProperLocallyFreeQuotientProof.md)
- `properAnalyticLocallyFreeHomAlgebraization` proves
  `ProperAnalyticLocallyFreeHomAlgebraizationStatement`. For finite locally free
  `𝒪_R`-modules `E` and `E'`, every morphism between their analytifications
  is `(complexModuleAnalytification R).map φ` for a morphism `φ : E ⟶ E'`. Its proof derives the
  algebraicity of holomorphic sections of regular matrix cocycles from Chow's theorem for compact
  immersed complex manifolds.
  [ProperLocallyFreeHomAlgebraizationProof](ProperLocallyFreeHomAlgebraizationProof.md)

The reduction follows Serre's deduction of GAGA Théorème 3 from Lemme 8 and Théorème 2 (n. 17,
printed p. 27). An epimorphism `p : E₀^an ⟶ M` comes from the first premise. The first premise is
applied again to `kernel p ⊞ M`, which is finite locally free because an epimorphism of finite
locally free modules splits locally, and gives an epimorphism from some `E₁^an`. Composing
with the projection onto `kernel p` and the kernel inclusion gives a map `E₁^an ⟶ E₀^an`.
The second premise algebraizes this map. Since analytification preserves colimits,
`M` is isomorphic to the analytification of the cokernel of the algebraic morphism
`E₁ ⟶ E₀`, and this cokernel is finitely presented.

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  recomposed edition arXiv:math/0206203v2, literature ID `sga1-arxiv-math-0206203v2`, SHA-256
  `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`. Théorème 4.4, printed
  pp. 249–250, PDF pp. 265–266.
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  literature ID `serre-1956-gaga`, SHA-256
  `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`. n. 12, Théorème 3
  (printed p. 20) and n. 17 (printed p. 27).
