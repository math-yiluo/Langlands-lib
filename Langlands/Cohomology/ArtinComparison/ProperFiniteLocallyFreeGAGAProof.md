# Proper GAGA for finite locally free analytic algebras

`properFiniteLocallyFreeGAGA` proves `ProperFiniteLocallyFreeGAGAStatement`.
It algebraizes a finite locally free analytic algebra on the complex
points of a smooth proper complex scheme by a finite flat morphism.
After pullback along any algebraic open immersion, the section maps
commute with restriction and the fibre equivalences on affine opens
send a pure tensor `1 ⊗ b` to the class of the germ of the image of `b`.

The proof applies `properAnalyticLocallyFreeAlgebraizationReduction`
to `properAnalyticLocallyFreeQuotient` and
`properAnalyticLocallyFreeHomAlgebraization` to algebraize the underlying
analytic module. `properAnalyticAlgebraFrameAtlasReduction` uses this
algebraization to obtain analytic frames with regular transition
matrices. `properFiniteLocallyFreeGAGA_of_frames` then uses
`properAlgebraicCocycleSections` to make the multiplication and unit
regular in these frames. It glues the spectra of the resulting algebras
on affine opens and supplies the section and fibre comparisons.

The theorem is formulated from SGA 1, Exposé XII, Théorème 4.4 and
Corollaire 4.6. The proof implements this passage from module GAGA
to algebra GAGA through regular frame coordinates.
[Statement and source details](ProperFiniteLocallyFreeGAGA.md)
