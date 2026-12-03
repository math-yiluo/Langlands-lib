# The Harris level groupoid on admissible pointed bases

`cmLevelGroupoidPullbackAlong` takes a morphism with specified structural and point triangles. By substitution along the two equalities it uses `cmLevelGroupoidPullback`, so on representatives and witnesses it is the actual polarized pullback. The theorem `cmLevelGroupoidClassEquiv_pullbackAlong` identifies its map on isomorphism classes with `classTowerBaseChangeAlong`.

`CMPointedLevelGroupoid` and `cmPointedLevelGroupoidPullback` apply this construction on the Library's admissible pointed base category. The base supplies the existing finite-fibre, torsion, dual and Lie data, and the morphism supplies both triangles. The equivalent pointed class tower and its pullback are recovered by `cmPointedLevelGroupoidClassEquiv` and `cmPointedLevelGroupoidClassEquiv_pullback`.

`cmPointedBaseOfConnected` uses a geometric point of an admissible connected base to form an admissible pointed base. The other admissibility data come from the connected base, and `geometricFiberFinite` gives finite fibres at the chosen point. The naturality square `cmPointedEvaluationIso_pullback` is the unpointed evaluation square at this compatible choice of points.

The construction retains the actual polarized rational isogeny witnesses in the pointed moduli problem of Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, printed pp. 90–91 (PDF pp. 98–99). The compatible-family and admissible-base comparisons express the point independence of the class construction in the Library.
