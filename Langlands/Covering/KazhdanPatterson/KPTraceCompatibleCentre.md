# Compatible global central characters for the trace comparison

Flicker and Kazhdan, *Metaplectic correspondence*, §6, relate the central
characters by evaluating the covering character on the section over scalar
$n$-th powers. `WeilHilbertSymbol.placeCentralPower` is the composite of the
insertion of a local idele and the corrected global power homomorphism with
values in the adelic center. `placeCentralPower_finite` identifies its
underlying element with the inserted twisted local scalar power, while
`placeCentralPower_infinite` gives the Bruhat expression at infinity.

`WeilHilbertSymbol.exists_trace_central_characters` constructs a pair of
continuous unitary characters from the central character and sphericity
hypotheses of `KPTraceComparisonStatement`. The linear one is a central
character of the cuspidal realization and gives the prescribed scalar
characters at the selected finite places via the given completion
equivalences. The character of the covering center agrees with the prescribed
coefficient character, is trivial on the intersection with the automorphic
subgroup for the rational lift, and on every `placeCentralPower` has the
value of the linear character on the inserted local idele. This result uses
no test functions or spectral decomposition.

The proof takes the unitary linear character from
`cuspidalSplitCentreUnitaryCentralCharacter`, identifies its finite
restrictions by `eq_kpTraceLocalCharacter` and verifies the local torsion
condition by `centralIdeleCharacter_local_torsion`. Positive scalars act
trivially by the split-center hypothesis. For the extension step, the local
topological groups are Hausdorff because their projections to general linear
groups are local homeomorphisms. Indeed, a specialization maps to an equality
and the two points lie in a common open set of injectivity. This gives the
$T_1$ property, hence the Hausdorff property for a topological group. Apply
`exists_unitary_adelic_central_character` and restrict its scalar identity
to the individual places.
