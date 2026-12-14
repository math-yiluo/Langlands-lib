# Normalized orbital matching through semisimple slices

`KPOrbitalMatchVia` is `KPOrbitalMatchAt` with an existential stabilizer
isomorphism whose underlying map on units agrees with a given algebra map.
This records how stabilizers compare inside a common ambient group.

Let $A$ be a nonzero finite-dimensional semisimple algebra with its module
topology over a nonarchimedean local field of characteristic zero. Let left
multiplication by $S$ be semisimple and write $B=C_A(S)$. Fix Haar measures on
both unit groups. By `kpSliceOrbitalMatch`, for every Schwartz–Bruhat test on
$A$ there is a test on $B$, and conversely, such that for all $X$ sufficiently
near $S$ in $B$ the following hold.

* Regularity of $X$ in $B$ is equivalent to regularity in $A$.
* At regular points the tests match via the inclusion of $B$ in $A$, with
  orbital integrals normalized by the square roots of the absolute adjoint
  discriminants.

The proof uses `kpSemisimpleSlice_exists` and applies
`KPSemisimpleSlice.match_both` to the resulting slice. By `sliceRegularSet`
regularity agrees on the slice. The transporter condition gives the continuous
stabilizer isomorphism `sliceConjugationCentralizerEquiv`. In
`KPSemisimpleSlice.delta`, `adjointEtaWeight_slice` gives the extra factor in
the ambient normalization. The transverse intertwiner is injective at $S$, so
the constant coefficient of its characteristic polynomial is nonzero there.
This coefficient varies continuously. By the ultrametric inequality its
absolute value is constant near $S$. Write $c>0$ for the square root of that
value.

Use `kpPrincipalSliceMatch_both` to obtain tests with matching unnormalized
orbital integrals. The pushforwards of the stabilizer measures agree in the
ambient group by the stipulated measure preservation. Thus
`KPPrincipalSliceMatch.orbital` gives the unnormalized identity on each
compatible pair, and `KPOrbitalMatchAt.of_compatible` supplies the required
quotient measures. Multiplying the slice test by $c$ gives the normalized
identity. When starting with a prescribed slice test, apply the construction
to that test divided by $c$.
