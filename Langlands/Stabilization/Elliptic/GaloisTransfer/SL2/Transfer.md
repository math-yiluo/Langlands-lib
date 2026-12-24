# The regular endoscopic correspondence for SL₂

`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferStatement` gives the
[regular transfer relation](../RegularTransfer.md) in trace coordinates.
It concerns all triples with at least one endoscopic class in the
strongly regular elliptic sum. The triples are the general
`GaloisEllipticTriple`s of [GaloisTriple](../../GaloisTriple.md), whose
extension need not have a section over the Galois group. It makes no classification claim about
triples whose sum has empty index set.

Let \(F\) be a number field, \(G=\mathrm{SL}_2\), \(I\) a trace index
with chosen presentations of the quadratic extensions, and \(e\) a
[parametrization of strong classes](../../SL2/StrongIndex.md) inducing \(I\) on
geometric classes. For any matrix dual model of \(G\) and any
[section of the elliptic triples](../RegularCoefficient.md) the
statement asserts the existence of a `TransferIndex`. Its injection
into the section has image exactly the representatives with a nonempty
`EndoscopicClasses`. The two kinds of indices have the following data.

* `none` selects the identity contribution. `NeutralTransfer` includes
  an \(F\)-isomorphism from \(G\) to the endoscopic group and a bijection
  between nonsplit traces \(t\) and the endoscopic classes. The class at
  \(t\) comes from the pair \((e(t),1)\) and from no other pair.
* `some E` selects the contribution of the quadratic extension \(E/F\).
  `TorusTransfer` includes an \(F\)-isomorphism from the norm-one torus
  \(T_E\) to the endoscopic group and a bijection from its regular
  rational points to the endoscopic classes. The class at \(z\)
  corresponds precisely to pairs with strong class \(e(I.tr(E,z))\)
  and nonidentity \(\kappa\).

In both cases [`SL2.classVia`](../../SL2/Transfer.md) requires the geometric class to be the image
of the indicated rational element under the group isomorphism.
The regularity restriction for \(T_E\) removes \(1\) and \(-1\).
The [trace fibre](../../SL2/TraceIndex.md) consists of \(z,z^{-1}\), giving the
two representatives counted before Labesse–Langlands (5.9).
This is the rank-one form of Kottwitz's Lemma 9.7. The trivial Kottwitz
element gives the full group, while the nonidentity element acts by
the sign on both root spaces of the dual group. Its connected
centralizer is a torus with the quadratic Galois action.

For every such indexing the statement also specifies the three
factors of the centre coordinates of the representative
(`ExtensionDatum.Coordinates`, see [GaloisCoefficient](../../GaloisCoefficient.md))
and their product `ExtensionDatum.value`,
\(\tau_1(G)\tau_1(H)^{-1}|\mathrm{Out}|^{-1}\), which is the coefficient of
the coefficient dictionary by `ExtensionDatum.comparison`.

| Contribution | \(\tau_1(G)\) | \(\tau_1(H)\) | \(\lvert\mathrm{Out}\rvert\) | \(\iota\) |
|---|---:|---:|---:|---:|
| Identity | 1 | 1 | 1 | 1 |
| \(T_E\) | 1 | 2 | 2 | \(1/4\) |

For every choice of `TorusDatum E` the latter coefficient equals
`TorusDatum.iota` of the [explicit matrix datum](../../SL2/LabesseLanglands.md).

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–757, character average following (5.8), two representatives
  and the restriction in (5.9).
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §9.4 and §§9.6–9.7, pp. 393–396, especially the passage from
  (9.6.5) to (9.6.6) and Lemma 9.7.
