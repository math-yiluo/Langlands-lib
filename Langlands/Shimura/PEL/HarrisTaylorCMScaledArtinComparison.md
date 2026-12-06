# The canonical Artin comparison on the scaled Harris CM tower

The complex scheme diagram `cmHarrisScaledComplexOverDiagram` retains
the maps over \(\mathbf C\) of the scaled level and torsion stage
category. Base change of the étale geometric transporter maps shows
that these arrows are étale.

Assume the Artin unit is invertible and the higher classical direct
images of analytified finite locally constant coefficient sheaves
vanish at every complex level. The Harris torsion coefficients are
finite locally constant, so the canonical Artin comparison is
invertible at every vertex.

`cmHarrisScaledTopologicalTorsionCohomology` uses ordinary cohomology
of the analytifications of these coefficient sheaves. Its arrows
are the ordinary pullbacks with the analytifications of the scaled
geometric coefficient maps. Composing the canonical comparison of
étale coefficient diagrams with complex base change gives
`cmHarrisScaledTopologicalTorsionCohomologyIso`. Its source is the
underlying geometric torsion cohomology diagram after forgetting the
Galois action.
