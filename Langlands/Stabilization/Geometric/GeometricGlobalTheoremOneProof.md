# Proof of geometric Global Theorem 1

`geometricGlobalTheoremOne` proves `GeometricGlobalTheoremOneStatement`
by supplying the ten results used in `geometricGlobalTheoremOne_of`.
The proof gives both comparisons at the original set of places $V$.
The case distinction determines where to extract the unipotent coefficients.

If $V$ contains a finite place $q$, the trace hypothesis supplies
`AdmissibleTraceData` at $V$. The assembly applies `HeckeSystem.comparison`
there. It uses `coefficientRecursion`, `coefficientRange` and
`unipotentVanishing` to obtain the identities to which
`heckeCoefficientComparison` applies. The place $q$ allows coefficient
extraction at this same level.

If every place in $V$ is archimedean, the second hypothesis supplies
descent at $V$ and `GoodPlaceData` outside a finite exceptional set.
Infinitude of the finite places gives one $q$ outside this set.
`GoodPlaceData.unipotentComparison` uses the preceding comparison at
$V\cup\{q\}$ for the systems in the good-place data. The same $q$ works
for the proper Levis and the auxiliary systems. The ordinary rows use
`unipotentReturn` and `unipotentTestReturn`. The auxiliary reindexing
uses `leviRearrangement` and `unramifiedLeviSingle`. Together with
`invariantGeneration` and the stable span supplied by the Hecke system,
these give the unipotent comparison back at $V$.

Finally `UnipotentComparison.ellipticComparison` extends the comparison
to admissible elliptic elements by descent at $V$. In the archimedean
branch the assembly supplies `regularOrbitTranslation` to the compatibility
law for the regular normalization. This proves that central translation
preserves stably null tests at $V$, as required for stable descent after
removing $q$.
