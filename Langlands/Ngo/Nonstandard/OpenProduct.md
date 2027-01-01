# Paired products on a common comparison open

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.6 and 8.8.3–8.8.7, passes from comparison on a transverse open to comparison at parameters with prescribed local behaviour. This module separates the two uses of simplicity in a conditional reduction to the jet product argument.

## Geometric input

`HasOpenModels` fixes a curve, two cameral charts, two defect bounds, the number of marked discs and a jet length of at least two. It asks for arbitrarily positive square twists with coordinates and prescribed jets. Once restriction to the jets is surjective, it requires an open $O$ in the ambient parameter space, a compatible representation of the first base and an isomorphism of twisted coefficient schemes. Composition with the induced isomorphism of section functors represents the second base on the same affine space.

The open must satisfy the geometric membership test `AllowsSimple` from `SimpleProduct`. `HasOpenFibers` asks for paired products at finite parameters in $O$ whose geometric sections have the prescribed jets and simple discriminant away from the marked support. It uses the canonical lift to $O$ over the field of the pair. The `HasFiberModels` input there comprises the stable stalk identifications at the parameter, marked models on flat neighbourhoods, and the torsor descriptions at points where both discriminants are simple everywhere. At the prescribed parameter the zeros at the marks may have higher order. The trace pair and the complexes may depend on the specialization.

## Reduction

`HasOpenModels.jetModels` chooses a twist above the requested bound and the three thresholds from `simpleOpenThreshold`, `fiberThreshold` and `openFiberThreshold`. The first proves that $O$ meets the prescribed fibre. The second gives geometric simplicity at the generic point. By `SimpleGeneric.shrink` there is a smaller open $U$ meeting the fibre on which the finite specializations with those jets satisfy the simplicity test away from the marks.

Apply `openFiberThreshold` on $O$ to each such specialization from $U$. The lift in that theorem agrees with the composite through $U$ because both maps agree after the open immersion from $O$ to the ambient space. This gives `HasJetFibers` with comparison scheme $O$, even though only the parameters in $U$ enter the jet argument. The smooth open of simultaneous lissity used in that comparison can be different from $U$.

`LocalPair.HasOpenProducts` also requires the local Picard presentations, fixed-field conditions and neutral kernels. `nonstandard_of_open_products` uses these hypotheses for every local pair and applies `nonstandard_of_jet_products`. It retains the ten explicit cohomological and support hypotheses of that theorem. The construction of the geometric and local models and the discharge of those ten hypotheses are outside this reduction.
