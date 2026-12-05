# Detection of orbital integrals on restricted matrices

The proof uses the global argument of Deligne–Kazhdan–Vignéras, A.2.c–d, with the
character weight proposed by Waldspurger in the proof of Lemme III.1. The source
references and the open-set formulation are given in the
[statement](KappaRestrictionOrbitalDetectionStatement.md).

`kappaRestrictionOrbitalDetection_of_localInputs` globalizes the cyclic local
extension and extends `κ` to a finite-order norm-kernel class character. At two
distinct unramified inert places it uses the local cuspidal test and the
classification of regular elements whose centralizer is in the determinant
character's kernel. These results produce nonempty open sets in the upper
matrix groups with regular elliptic restrictions. Weak approximation chooses an
upper rational matrix meeting both open sets and the pullback of the prescribed
set at the distinguished place.

The proof restricts that matrix in a number-field basis. At the distinguished
place it transports the localized basis across the completion isomorphisms and
conjugates to the given local basis. At the first inert place it pulls the
cuspidal test back by the conjugation supplied by the open set construction.
These transports preserve the determinant character, carry the local orbital
nonvanishing to the group-scheme points, and carry the trace vanishing hypothesis
to the pulled-back distinguished test with the pushed-forward Haar measure.
The second inert place supplies regular ellipticity, hence regular semisimplicity
of the rational matrix. The adelic centralizer determinants are norms, so the
weight is trivial there.

The split scalar torus, the open kernel of the distinguished local weight, and
the transported tests meet the hypotheses of `weightedGlobalDetection_false`.
It yields a contradiction between the assumed local trace vanishing and the
nonzero weighted orbital integrals at the selected point. The proof transports
the representations using a universe lift of their carriers, so the three
universes in the statement are independent.

`kappaRestrictionOrbitalDetection` applies this argument with
`kappaUnramifiedCuspidalTest` and `kappaTrivialCentralizerRestriction` at the
universes of the auxiliary completions.
