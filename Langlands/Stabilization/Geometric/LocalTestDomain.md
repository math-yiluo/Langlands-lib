# Central translates and the domains of the local epsilon maps

Arthur, *A stable trace formula III*, §3, pp. 27–28, defines two
restrictions on local tests using the translates of the unipotent
basis. `TranslatedUnipotent` uses a set of indices \(Z\) for central
representatives in the source group, with semisimple fibres equal to
the corresponding singletons. A basis \(b_{z,j}\) of geometric
distributions over each such fibre has a common label set \(J\)
with a distinguished subset `par`.

For a linear map \(q:H\to X.\mathrm{tests}.Q\) to the orbital
quotient, evaluate \(b_{z,j}\) at \(qf\). For compact source tests
one can take `X.tests.classOf`. The definitions use the kernels
`Ordinary.TestRestrictions.localDoubleZero` and `localZero`.

* `doubleZeroSpace` imposes zero for every \(z,j\). The basis spans
  the annihilator of all classes with zero germ at the specified
  centre, by `GermCentre.distributions_eq`. Dual separation then gives
  `mem_doubleZeroSpace`, the equivalent vanishing of the regular
  orbital integrals near each centre.
* `zeroSpace` uses only \(j\in\mathrm{par}\), so it contains
  `doubleZeroSpace`. The elliptic labels are the complement.
* `unsZeroSpace` intersects `zeroSpace` with the preimage of the
  common kernel of the stable rows for the quasi-split source.

All three spaces are preimages of the corresponding subspaces on the
orbital quotient. `ordinaryCentral` identifies the support space in
the ordinary germ formula with the space of the translated basis.
For a test in `zeroSpace` it supplies the parabolic part of the
central alternative for (3.3), leaving the elliptic comparison as a
hypothesis. `stableCentral` does the same for the principal stable
alternative in (3.5), with the stable kernel condition needed to
discard the stable coordinates. Only the nonstable elliptic
coefficients need a separate vanishing hypothesis there.

## Induction of the parabolic labels

`InductionTable` specifies a family of proper source Levis with
central representatives mapping to the chosen ambient ones. It takes
two ordinary basis identities as inputs. Each parabolic column is
the transpose of a normalized constant term on some lower elliptic
column. Conversely the transpose on every lower basis column is in
the span of the parabolic columns. The second condition allows linear
combinations, including those arising from induction in stages.

`spansInduced` first realizes each parabolic column in one summand
of the sum of the induced spaces. For the other inclusion it tests
the transpose on a basis in each lower space and maps the given
span through \(q^\vee\). `Ordinary.Local.parabolicVanishing` now
gives both the characterization by zero germs of the listed constant
terms (`zero_iff`) and vanishing at singular auxiliary distributions
for regularly matching constant terms (`singular_zero`, cf. p. 36).
The latter also requires proximity of the rows and detection on the
matching locus.

The results are relative to the chosen central representatives,
translated bases and orbital class map. In applying them to a fixed
central character one must realize the required translated
evaluations by this map and cover all the central classes of the
quotient. The construction of such a realization and the two
induction identities are outside these assertions.
