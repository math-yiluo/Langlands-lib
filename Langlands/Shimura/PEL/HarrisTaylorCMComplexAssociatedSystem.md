# The finite-torsor description of the complex étale coefficient system

`cmHarrisComplexCoefficientEtaleDiagram` takes the exact geometric Harris
coefficient covers and pulls each one back along the projection from the
complex level. The construction uses the original group diagram and its
action on the lattice reductions. Each pullback is again a finite
geometric torsor, so the associated system uses coefficient reduction
and the inverse of the finite-cover comparison at every transition.

`cmHarrisComplexEtaleCoefficientSystemAssociatedIso` identifies the
complex étale coefficient system with this associated system. It first
applies inverse image to the geometric associated-system comparison and
then uses the natural comparison of inverse image with finite-torsor
descent. These are isomorphisms of the entire reduction diagrams.

The level covers and their actions on the lattice reductions are from
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), §III.2, printed pp. 94–95 (one-based PDF pp. 102–103).
The comparison here concerns their pullbacks along the complex
base-change projection.
