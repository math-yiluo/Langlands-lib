# Classical associated coefficient sheaves on the Harris complex level

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, pp. 94–95, build the finite-level coefficient sheaves from the Galois
covers between levels and the reductions of a stable lattice. This module
describes the complex analytic version of these sheaves on the complex level
`X = (cmHarrisComplexOverTower …).obj U`. It uses the site
`TopCat.LocalHomeomorphOver.topology` of local homeomorphisms over the complex
points `ArtinComparison.complexPoints X`. The coefficient prime is
`ℓ = harrisCoefficientPrime p`, and the coefficients are modules over
`HarrisCoefficientIntegers K p`.

## The classical associated system

`cmHarrisComplexClassicalAssociatedCoefficientSystem` is the inverse system,
indexed by `ℕᵒᵖ`, of sheaves on the local-homeomorphism site given by
`ArtinComparison.classicalAssociatedSystem`. It is applied to:

- the coefficient covers on the complex level,
  `cmHarrisComplexCoefficientEtaleDiagram`, which are finite geometric torsors
  (`cmHarrisComplexCoefficientEtaleDiagram_isFiniteGeometricTorsor`);
- the finite coefficient diagram `cmHarrisCoefficientDiagram D ρ p U ℓ _`.

At stage `n` it is the sheaf associated to the topological cover of complex
points and the `n`-th coefficient module, with its action of the covering
group. Its transition maps are the classical inverse images of the étale
transition maps.

## Comparison with the topological coefficient system

`cmHarrisComplexTopologicalCoefficientSystemAssociatedIso` is a natural
isomorphism of inverse systems from `cmHarrisComplexTopologicalCoefficientSystem`
(the classical inverse image to opens of the complex étale coefficient
system) to the classical associated system followed by restriction to
ordinary opens (`opensSheafEquiv`). It is the composite of three
isomorphisms:

- the identification of the complex étale coefficient system with the system
  associated to the base-changed Harris torsors
  (`cmHarrisComplexEtaleCoefficientSystemAssociatedIso`);
- the classical inverse-image comparison for associated sheaves
  (`ArtinComparison.inverseImageAssociatedSystemIso`);
- the unit of the equivalence between sheaves on opens and sheaves on the
  local-homeomorphism site.
