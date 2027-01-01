# Transfer of the regular elliptic pairs of `SL₂` from the torus triples

The module `Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferReduction` reduces
`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferStatement`
([`Transfer`](Transfer.md)) to its inputs. The triples are the general elliptic triples
`GaloisEllipticTriple` of [GaloisTriple](../../GaloisTriple.md).

## `TorusTriplesStatement`

For every number field `F`, presentation `p` of the quadratic extensions, trace
parametrization `I`, bijection `e` between elliptic traces and strong classes with
`(e t).geometric = I.cl t`, matrix L-group `L`, dual model `M` of `SL₂` and quadratic
extension `E`, there is a general elliptic triple `A` such that every general elliptic
triple `B` equivalent to `A` carries a `TorusTransfer I e M B E`. Mathematically, `A` is the
endoscopic triple whose endoscopic group is the torus `E¹` of norm-one elements. The
statement asserts only the existence of some such `A`. It is an intermediate statement of
this reduction, not part of Kottwitz's formulation.

## `transfer_of`

`transfer_of hT hC hK hTor : TransferStatement` is proved from

- `hT : GaloisTransfer.RegularTransferStatement` (the regular transfer of strongly regular
  elliptic pairs, [`RegularTransfer`](../RegularTransfer.md)),
- `hC : GaloisTransfer.EndoscopicPairCorrespondenceStatement`
  ([`EndoscopicPairCorrespondence`](../EndoscopicPairCorrespondence.md)),
- `hK : GaloisTransfer.RegularCoefficientStatement`
  ([`RegularCoefficient`](../RegularCoefficient.md)),
- `hTor : TorusTriplesStatement`.

The proof is a pairing. The first conjunct is
`nonempty_transferIndex_of strongIndex hT hC I e he M R (hTor F p I e he L M)` from the module
`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferAssembly`. The second conjunct
is `coefficients_of hK hC strongIndex` from the module
`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferCoefficient`. It gives the
orders of the outer automorphism groups, the Tamagawa factors and the coefficients of the
neutral and torus indices. Here `strongIndex` is the Library's proof of
`SL2.StrongIndexStatement` (module `Langlands.Stabilization.Elliptic.SL2.StrongIndexProof`).
`coefficients_of` itself uses the Library's proof `realization` of the realization
statement for `SL₂`.

The axioms used are `propext`, `Classical.choice` and `Quot.sound`.
