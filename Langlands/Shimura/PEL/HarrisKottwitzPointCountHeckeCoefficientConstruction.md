# Point-count coefficients for a tame Hecke arrow

`cmHarrisPointCountHeckeCoefficients` constructs `PointCountHeckeCoefficients`
for the stable lattice system at the chosen coefficient place. A power of
the coefficient prime carries the tame translate of the lattice back into
the lattice. The represented level maps are finite étale, and the common
frame torsor identifies its projection with the represented refinement map
and supplies surjectivity.

On the represented refinement, both frame evaluations factor through
evaluation in the common frame. The first projection of the composite
pullback gives the required lifted frame for each leg. Naturality of
evaluation in the coefficient action identifies the middle map with the
reduced lattice transport, and the inverse comparison on the forgetting leg
cancels its forward comparison.

The construction supplies the coefficient transport for the tame Hecke
correspondence used in Kottwitz's *On the λ-adic representations associated
to some simple Shimura varieties*, §5, pp. 661–663. It combines
`cmHarrisPointCountHeckeCoefficientMap` with the frame evaluations of
`EtaleInverseImageFrameEvaluation`. The latter compare restriction to the
common refinement with evaluation in the chosen frame of each pullback.
