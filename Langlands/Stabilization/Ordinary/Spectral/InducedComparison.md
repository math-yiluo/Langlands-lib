# The unitary contribution minus the discrete contribution

Arthur, *A stable trace formula I*, §10, pp. 144–146, reformulates
Proposition 10.7 using the differences of the unitary and discrete
distributions. The input for the spherical factors is (8.10) on
p. 111. The distributions use (7.11)–(7.12) on p. 101 and the level
interpretation on p. 113. Each inducing measure has the normalization
of (3.11) on p. 45 with the Weyl ratio \(|W_0^M|/|W_0^G|\) applied
in the outer sum. The stable correction has unit weight at the
principal datum.

`InducedComparison` works at a fixed vertex, radius and level test.
It uses the spherical rows of `OutsideComparison`, the specialized
identity on matching Levis, transport with Weyl counting data, and
the estimates for the orbit matrices of `InducedRows`. For a
quasisplit source it also requires an identification of the Levis
with those on the quasisplit form, preserving the Weyl ratios, and a
self datum of weight one at each Levi.

* `proper` collects the lower expansions on matching tests by
  `Series.proper_integral`. The local formula and vanishing of the
  spherical rows allow `Weyl.comparison` to move the invariant terms
  to the inner Levis. Each integral is then inverted at its specified
  inducing measure. The remaining correction is the stable total on
  the quasisplit form, multiplied by \(\epsilon(G)\).
* `Principal.total` rewrites the correction. Injectivity of the map
  from level classes to global elliptic classes proves uniqueness
  of the self datum. All other rows of the correction are zero by
  the definition of `OutsideRow.correction`. `integrable` transports
  the estimates back and subtracts the integrable extension terms to
  obtain integrability of the principal contribution.
* `distributions` uses `induced_iff` to separate the two identities.
  The required ordinary equality for the quasisplit case follows
  from `UnitaryTuple.Inducing.induced` under the branch identifications.
  `adelic` gives the corresponding result with the discrete term
  evaluated on the adelic lift. This uses the compatibility modulo
  the transfer kernel, vanishing of omitted transfers and lower
  stability in `DiscreteLevel`.

The lower expansions, orbit and branch identifications, estimates,
counting results and spherical input are hypotheses. These statements
establish a conditional comparison of distributions. They do not
extract the pointwise identities (10.21)–(10.22).
