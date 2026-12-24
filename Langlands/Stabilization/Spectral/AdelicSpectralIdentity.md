# Spectral stabilization and the trace difference

This formulation of Mœglin–Waldspurger II, X.5.9–X.5.11, pp. 1218–1219,
separates the equivalence of the spectral identities from the geometric
problem of proving that the difference vanishes.

Work on one spectrum of pairwise inequivalent irreducibles with fixed
twisted character normalizations. The coefficients `d` realize the
normalized discrete traces through `M.Realizes K S N d`. The family `B`
exhausts the relevant elliptic data (`Exhausts false`) and satisfies
`B.Inputs N`, including the individual transfer comparisons and bounds.
At every level containing the ramified places, `B.SpectralIdentity d`
asks for

\[
  \pi^{\widetilde G}_{\mathrm{disc},\nu}(c^V)
   =\sum_{j\in E(V)}i(\widetilde G,G'_j)
     \sum_{\nu'\mapsto\nu,\ c'^V\mapsto c^V}
       \operatorname{transfert}\,\pi^{G'_j}_{\nu',\mathrm{st}}(c'^V)
\]

as equality of coefficient functions. The right side is `B.atPair`.
`UnitTraceIdentity` asks for equality of the corresponding traces
`M.value K V ν c f 0` and `B.pairTrace g ν c` on tests with unit
factors off \(V\). Here \(0\) denotes the induction parameter.
`TraceIdentity` includes the additional spherical tests of X.5.9.
Both quantify over all matching presentations from `AdelicPairTrace`.
The existence clause for the enlarged class uses `B.SphericalLifts`,
the factorization and spherical transfer input of X.5.6.

`AdelicSpectralIdentityStatement` asserts equivalence of these three
conditions and equality \(d=B.\mathrm{coefficients}\). For equivalence
with the summed discrete trace identity
\(S.\mathrm{trace}(d)=B.\mathrm{distribution}\) it additionally assumes
the separating multipliers `S.AdmitsPeaks N Set.univ` of the trace
determination argument in X.5.4.

Finally fix expansions on all tests with outside units. Assume triplet
descent, the proper geometric induction of X.3.5, weighted transfer as
in X.4.9, and `proper.SpectralInduction` on each expansion. The latter is
X.5.10 at the proper Levi labels in the expansion. The last clause says
that vanishing of the full difference at every such test and level,
and vanishing of the discrete difference there, are each equivalent to
the summed discrete trace identity. This is the application of the
reduction of X.5.11. No vanishing hypothesis on the original group is
used to formulate these equivalences.
