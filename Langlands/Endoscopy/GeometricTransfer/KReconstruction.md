# Continuous reconstruction of real Levi entries

In the image description of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(ii), pp. 95–96, one projects the compatible families of stable orbital classes to the elliptic entries. This module derives a topological statement from the occurrence equations and continuity of the restrictions in a real `KDiagram`. The stable quotients carry the quotient topologies of `ArchOrbital`, with Haar frames fixed.

`compatibleTests` is the simultaneous subspace of the product over all pairs. `projectedTests` is its projection in the elliptic product. Both use the subspace topology. For each occurrence of a pair, `occurrenceMap` is a continuous linear map from the entire elliptic product. A top occurrence takes an entry, and a proper occurrence applies the specified restriction to an entry.

Under `Covered` one can choose an occurrence for each pair. `reconstruct` forms the product of the corresponding continuous maps. The simultaneous equations give `atPair_projection` for **every** occurrence. Thus `reconstruct_projection` recovers the original compatible tuple and `reconstruct_eq` identifies the result at a pair with the value through any occurrence whenever the input lies in `projectedTests`. This also treats different embeddings into the same elliptic datum.

The resulting `projectionEquiv` is a continuous linear equivalence. Its forward map is a tuple of continuous coordinate projections and its inverse is the restriction of `reconstruct`. This conclusion needs neither an open mapping theorem nor a choice of inverse to transfer from the source. The reconstruction of a tuple outside `projectedTests` need not be compatible.
