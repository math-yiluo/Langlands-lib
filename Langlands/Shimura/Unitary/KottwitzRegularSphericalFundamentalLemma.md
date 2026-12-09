# Regular stable base change on unitary similitude charts

The module states the spherical and hyperspecial-unit fundamental lemmas for stable base
change at regular semisimple elements of the base group. The scope is every unramified
unitary similitude chart at every rational prime, including split and nonsplit charts.
The local extension in the two lemmas is the unramified extension of \(\mathbb Q_p\) of
degree \(l\) supplied by `UnramifiedExtensionDatum`.

## Matching on the regular semisimple locus

`UnramifiedExtensionDatum.RegularStableMatching X f φ` restricts `X.StableMatching f φ`
to `IsRegularSemisimple X.geometric γ`. In the geometric chart this means that every matrix
component of \(\gamma\) has separable characteristic polynomial. The predicate retains
the finite representatives for the ordinary stable conjugacy class and the Frobenius-twisted
norm fibre. It uses Haar measures giving the two hyperspecial levels volume one and
centralizer measures associated with a common tangent volume at \(\gamma\). It asserts
integrability for the ordinary and twisted orbit functions, equality of the Kottwitz-signed
stable orbital sums, and vanishing of the ordinary stable sum off the norm image.

`RegularSimilitudeSphericalFundamentalLemma` applies this predicate to `B.hom φ` and `φ`
for every supplied spherical base change `B` and every element `φ` of the spherical Hecke
algebra over the extension. `RegularSimilitudeUnitFundamentalLemma` applies it to `1` and
`1`, the characteristic functions of the two hyperspecial levels. The unit statement is
formulated directly for the extension datum.

Both statements inherit their chart and extension data from their semisimple versions.
A matrix with separable characteristic polynomial is diagonalizable over the algebraic
closure, so the regular semisimple hypothesis supplies the semisimple hypothesis of
`StableMatching`. Restricting to these elements gives the regular versions from
`SimilitudeSphericalFundamentalLemma` and `SimilitudeUnitFundamentalLemma`, respectively.

## Kottwitz's test functions and the purity argument

`RegularStableOrbitalMatchingOnAllStatement` applies `RegularStableOrbitalMatchingOn` to
`ChartFamily.all σ n`. For every prime, chart, embedding and positive \(j\), it asks for
`StableOrbitalMatchingAt B γ` at each regular semisimple \(\gamma\) for every test datum and
its supplied spherical base change. Here \(p\) is unramified in the CM field, as carried by
the test datum. The full `KottwitzTestFunctionMatchingStatement` implies this statement
by taking the regular semisimple clauses of `StableOrbitalMatchingIdentity`.

`RegularSimilitudeSphericalFundamentalLemmaImpliesKottwitz` states the implication from
the regular spherical lemma to this all-chart matching. It is the regular analogue of
`SimilitudeSphericalFundamentalLemmaImpliesKottwitz`. A test datum `D` supplies the chart,
extension of degree \([k_\nu:\mathbb Q_p]j\), and levels for an `UnramifiedExtensionDatum`.
The base change data of `B` supply its spherical map. The regular matching of `B.hom D.phi`
and `D.phi` at \(\gamma\) then gives the clause used in the test-function identity, with
the same centralizer measures.

In the purity route to Harris's Theorem 1.2 with multiplicity, the auxiliary Hecke
element is supported on elements regular at a place \(w\) above an auxiliary prime.
A nonzero orbital integral there forces the local conjugacy class of a contributing
rational element to meet this regular support. Separability of the rational element's
reduced characteristic polynomial can be checked over \(K_w\) and persists in every
geometric chart. Thus the comparison of the point count with the trace formula uses
the matching at \(p\) only for regular semisimple elements. This argument applies on
every chart, and `splitChartRegularStableOrbitalMatching` gives the split case.
[Purity route, §1(f)–(g)](../../../notes/harris/theorem-12-purity-route.md#1-lefschetz-numbers-and-automorphic-traces)

Kottwitz's passage from (5.1) to (5.2) is the source of the local test-function identity.
[Kottwitz 1992, §5, pp. 661–663](https://doi.org/10.1007/BF02100620)

The corresponding spherical programme is described in
[Regular stable base change for unramified unitary groups](../../../notes/harmonic-analysis/unitary-stable-base-change-fundamental-lemma.md).

## Sources

Page numbers are printed pages. Each identifier and SHA-256 fingerprint names the retained
copy.

- L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990),
  255–302. Theorem 1.1, p. 256, states the spherical identity at regular norms and the
  vanishing at regular elements off the norm image. The measure conventions are on pp.
  255–256. The reductions and stabilization are in §§6.1–6.2, pp. 282–291, and §6.3,
  pp. 294–295, extracts the local identities.
  `clozel-1990-fundamental-lemma-stable-base-change`,
  `05ca039ff13a9b502d218e542e582ff192d6d46ba34546623bef7d017f6800b8`.
  [Journal article](https://doi.org/10.1215/S0012-7094-90-06112-5)
- J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base
  stable*, Duke Math. J. 61 (1990), 519–530. Section 2, pp. 520–522, defines association
  and proves it for elementary functions in Proposition 3. Section 6, Théorème 10,
  pp. 528–529, gives the spherical matching using those functions.
  `labesse-1990-fonctions-elementaires`,
  `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
- R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compos. Math. 60
  (1986), 237–250. The matching convention and hyperspecial-unit theorem are on p. 239.
  Section 1, pp. 239–244, gives the unit comparison via fixed cosets and compatible
  centralizer measures.
  `kottwitz-1986-base-change-unit-elements`,
  `c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
  [Numdam](https://www.numdam.org/item/CM_1986__60_2_237_0/)
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257
  (1999). Section 3.7, pp. 90–91, gives the local argument for the off-norm clause in
  Proposition 3.7.2, with the obstruction to the global argument in the following remark.
  `labesse-1999-cohomologie-stabilisation-changement-de-base`,
  `0a1c3bf2f209be6708acafe2a076dca9665e7064ee8d4788f2e9a3825d8a7fcb`.
  [Numdam](https://www.numdam.org/item/AST_1999__257__R1_0/)
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665. Section 5, pp. 661–663, uses the base change
  of \(\phi_j\) to replace its signed twisted orbital sum in the point count.
  `kottwitz-1992-lambda-adic-simple-shimura`,
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
  [Journal article](https://doi.org/10.1007/BF02100620)
