# Finite locally free holomorphic modules on proper complex schemes are algebraic

Module `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraization`, namespace
`Langlands.Cohomology.ArtinComparison`. The module states the proposition
`ProperAnalyticLocallyFreeAlgebraizationStatement` and does not prove it.

## Statement

Let `R` be a scheme over `Spec ℂ`, written as an object of `Over (Spec (.of ℂ))`, whose
structure morphism is smooth and proper (`Smooth R.hom`, `IsProper R.hom`). Let `M` be a sheaf
of modules over `complexHolomorphicRings R`, the holomorphic functions on the space of complex
points `complexPoints R` viewed as a sheaf of rings. Suppose that `M` is finite locally free
(`IsFiniteLocallyFreeModule M`): each complex point has an open neighborhood on which `M` is
isomorphic to a free sheaf of finite rank.

Then there is a sheaf of modules `F : R.left.Modules` of finite presentation
(`SheafOfModules.IsFinitePresentation`) together with an isomorphism
`(complexModuleAnalytification R).obj F ≅ M`. Finite presentation means that `R.left` has an
open cover on each member of which `F` is the cokernel of a morphism between free sheaves of
finite rank; on the noetherian scheme `R.left` these are the coherent modules.

`complexModuleAnalytification R` (module
`Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification`) is Mathlib's pullback
`SheafOfModules.pullback` along the continuous map `complexPointToScheme R` and the ring map
`complexAnalytificationRingMap R`. It is the analytification `F ↦ F^an = φ^* F` of SGA 1,
Exposé XII, 1.3, for the canonical morphism `φ : X^an → X`. `IsFiniteLocallyFreeModule` is
defined in `Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules`. In the language
of complex geometry, `M` is the sheaf of sections of a holomorphic vector bundle on the compact
complex manifold `R(ℂ)`, with rank allowed to vary between connected components, and the
proposition says that it is the analytification of a coherent algebraic sheaf.

## Relation to the source

A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
recomposed edition arXiv:math/0206203v2; literature ID `sga1-arxiv-math-0206203v2`, SHA-256
`8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`. Printed page `p` of
Exposé XII is PDF page `p + 16`.

- Théorème 4.4 (printed p. 249, PDF p. 265): for a proper `ℂ`-scheme `X`, the functor
  `F ↦ F^an` from coherent `O_X`-modules to coherent `O_{X^an}`-modules is an equivalence of
  categories. Part 2) of the proof (printed p. 250, PDF p. 266) shows essential surjectivity.
  It reduces to the projective case by Chow's lemma (EGA II 5.6.1) and noetherian induction
  on `X`, using the comparison of direct images under proper morphisms (Théorème 4.2) and
  the comparison of `Ext` groups obtained from Corollaire 4.3.
- In 1.3 (printed p. 241, PDF p. 257), coherence of `O_{X^an}` (Oka's theorem) is recalled. In
  particular a finite locally free `O_{X^an}`-module is coherent, so Théorème 4.4 applies to
  `M` and gives a coherent `F` with `F^an ≅ M`.

The projective case is J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst.
Fourier 6 (1956), §12, Théorème 3 (printed p. 20); literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`. For every coherent analytic
sheaf on `X^an`, with `X` a closed subvariety of projective space, it gives a coherent
algebraic sheaf whose analytification is isomorphic to it.

The proposition is the case of Théorème 4.4 for finite locally free analytic modules on a
smooth proper scheme. The smoothness hypothesis matches the scope of the Library's holomorphic
functions: `complexHolomorphicSheaf R` consists of scalar holomorphic functions on complex
points, which describes the analytic structure sheaf of a smooth scheme. The
proposition asserts only finite presentation of `F`. Local freeness of `F` is the separate
proposition `AnalyticLocallyFreeDescentStatement` in
`Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescent`.
