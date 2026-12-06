# Local freeness descends along complex analytification

Module `Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescent`, namespace
`Langlands.Cohomology.ArtinComparison`. The module states the proposition
`AnalyticLocallyFreeDescentStatement` and does not prove it.

## Statement

Let `R` be a scheme over `Spec ℂ`, written as an object of `Over (Spec (.of ℂ))`, whose
structure morphism is smooth (`Smooth R.hom`). Let `F : R.left.Modules` be a sheaf of modules
over the structure sheaf of `R.left`, and suppose:

- `F` is of finite presentation (`SheafOfModules.IsFinitePresentation`): there is a cover of
  `R.left` by opens on each of which `F` is the cokernel of a morphism between free sheaves of
  modules of finite rank. On a locally noetherian scheme such as `R.left` these are the
  coherent modules.
- The analytification `(complexModuleAnalytification R).obj F` is finite locally free
  (`IsFiniteLocallyFreeModule`): each point of the space of complex points `complexPoints R`
  has an open neighborhood on which this sheaf of modules over the holomorphic functions is
  isomorphic to a free sheaf of finite rank.

Then `F` is finite locally free: every point of `R.left` has an open neighborhood `U` with an
isomorphism from a free sheaf of finite rank to the restriction `F.over U`. The rank may depend
on the point.

`complexModuleAnalytification R` (module
`Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification`) is Mathlib's pullback
`SheafOfModules.pullback` along the continuous map `complexPointToScheme R`, which sends a
complex point to the image of the closed point, and the ring map
`complexAnalytificationRingMap R` from the structure sheaf to the holomorphic functions. It is
the analytification `F ↦ F^an = φ^* F` of SGA 1, Exposé XII, 1.3, for the canonical morphism
`φ : X^an → X`. `IsFiniteLocallyFreeModule` is defined in
`Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules`.

## Relation to the source

A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
recomposed edition arXiv:math/0206203v2; literature ID `sga1-arxiv-math-0206203v2`, SHA-256
`8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`. Printed page `p` of
Exposé XII is PDF page `p + 16`.

- Théorème et définition 1.1 (printed pp. 239–240, PDF pp. 255–256) states that for a scheme
  `X` locally of finite type over `ℂ` and a point `x` of `X^an`, the local map
  `O_{X,φ(x)} → O_{X^an,x}` induces an isomorphism of completions; in particular `φ` is flat.
- Proposition 1.3.1 and its proof (printed pp. 241–242, PDF pp. 257–258) use that
  `O_{X,φ(x)} → O_{X^an,x}` is faithfully flat at each closed point `φ(x)`, and that `X` is a
  Jacobson scheme (EGA IV 10.4.8), to conclude that `F ↦ F^an` is faithful.

The statement above is derived from these two facts by the following argument, which
the module records as a target and does not formalize. Let `x` be a complex point and
`y = φ(x)`. The stalk of `F^an` at `x` is `F_y ⊗_{O_{X,y}} O_{X^an,x}`, which is free of
finite rank. Faithfully flat descent makes `F_y` a flat `O_{X,y}`-module. It is finitely
presented, so it is free of finite rank, and `F` is free of finite rank on a neighborhood of
`y`. The open set of points where `F` is locally free therefore contains every closed point
of `R.left`, and by the Jacobson property it is all of `R.left`.

The hypothesis that `R` is smooth over `ℂ` keeps the statement within the scope of the
Library's holomorphic functions: `complexHolomorphicSheaf R` consists of holomorphic functions
on complex points and does not see nilpotent structure. Without reducedness the conclusion
fails: for `R = Spec ℂ[ε]` with `ε² = 0` and `F` the module `ℂ[ε]/(ε)`, the analytification is
free of rank one over `ℂ`, while `F` is not locally free over `ℂ[ε]`.
