# Proper GAGA for finite locally free algebras from vector-bundle GAGA

This module proves `ProperFiniteLocallyFreeGAGAOfFramesStatement` as
`properFiniteLocallyFreeGAGA_of_frames`. Proper GAGA for finite locally free
analytic algebras (`ProperFiniteLocallyFreeGAGAStatement`) follows from the
frame atlas statement `ProperAnalyticAlgebraFrameAtlasStatement` and the
global-section statement `ProperAlgebraicCocycleSectionsStatement`. This
module proves only the implication. It does not prove either hypothesis.

## Assembly

Let `R` be a smooth proper complex scheme and
`s : complexHolomorphicSheaf R ⟶ A` a finite locally free analytic algebra.

1. The frame atlas statement gives an algebraic frame atlas `F`.
   `AlgebraicFrameAtlas.nonempty_algebraicAlgebraAtlas`
   (`ProperGAGAFrameCoordinates`) applies the global-section statement to
   refine it to an `AlgebraicAlgebraAtlas` `G`, whose multiplication and unit
   have regular coordinates.
2. `G.algebraizationOver` is the algebraization `G.algebraization`
   (`ProperGAGAAlgebraization`) as a complex scheme, and
   `G.algebraizationOverHom` is its structure morphism to `R`. Its
   underlying morphism `G.algebraizationHom` is finite and flat, by the
   instances in `ProperGAGAAlgebraization`.
3. For an open immersion `j : X ⟶ R` and a pullback square of `q` and `i`
   along `j` and the structure morphism, `G.finiteGAGAComparison j q i h`
   assembles the comparison `FiniteGAGAComparison s j q`. Its fields are
   `squareSectionMap` and `squareSectionMap_restrict`
   (`ProperGAGASectionMap`), and `squareFibreEquiv` and
   `squareFibreEquiv_tmul` (`ProperGAGAFibre`).

## The supporting modules

- `ProperGAGAFrameCoordinates`: coordinates in frames, the cocycle property
  of transition matrices, and the refinement of a frame atlas to an algebra
  atlas using the global-section statement.
- `ProperGAGAAlgebraicSections`: the algebraic sections of `A` over
  algebraic opens, and their localization on basic opens of affine opens.
- `ProperGAGAAlgebraization`: the scheme glued from the spectra of the
  algebraic sections over affine opens, finite and flat over `R`.
- `ProperGAGASectionMap`: the map from sections of the algebraization, or
  of its base change to an open subscheme, to sections of `A`.
- `ProperGAGAFibre`: the identification of algebraic and analytic fibres at
  complex points.

## Sources

The route is that of SGA 1, Exposé XII, Théorème 4.4 and Corollaire 4.6,
which deduce the equivalence between finite locally free algebras on a
proper complex scheme and on its analytification from Serre's GAGA
(n° 12, Théorèmes 1–3). The modules realise the algebraic sheaf of algebras
as a subsheaf of `A` defined by frames, instead of through coherent
analytic sheaves.
