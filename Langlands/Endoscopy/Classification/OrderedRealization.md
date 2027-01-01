# Ordered transfer for a geometrically realized packet system

`OrderedRealizationStatement` is a sufficient criterion for the local
transfer comparison used in `PacketTable.AubertFamily.endoscopic_of_aubert`.
Fix a characteristic-zero nonarchimedean local field `F`, a local packet
system `L`, and a co-tempered key `x` within the degree bound of `U`.
The transfer `L.transfer K` must be the table of the specified orbital
atlas `Q`. The duality `U.J` must be the one obtained from the geometric
operators `T` on the same packet table. The representation universe is
`max (g+1) r` for `F : Type g`.

For each representative `s`, take arbitrary finite complex virtual
characters `v`, `vp`, `vn` on the ambient group and the two ordered factors.
Suppose the value of `v` on every supported ambient test equals the product
of the two factor values on every pair matching it. Then the same equality
holds for their three Aubert realizations. The ambient realization uses
`s` and both factors use the identity component. The two conclusions
`Transfers.EndoscopicAubert` apply separately to the original transfer
and to `Transfers.row`, which rescales the tensor of the connected tests
by `tensorRatio` from `LocalIndex`. Each conclusion uses its own matching
relation in both premise and conclusion.

## Realization hypotheses

The input cuts and their orbit data are given in row coordinates. The
hypotheses require the following identifications and local geometry.

* In the ordinary case the table has an ordinary catalog. Each splitting
  satisfies `InnerKinds`, and its Levi rows agree up to relabelling with
  the packet rows that compute the Weyl signs.
* `GeometricOperators.ComponentCuts` applies to all three groups. It uses
  `StandardCuts` for a connected group. For full even orthogonal groups,
  `OrthogonalCuts` distinguishes the inner and outer components in positive
  degree and gives the rank-zero condition on the inner endpoint.
* `MeasuredRows` specifies the atlas entry, measures and group orbital
  evaluations, including the mixed product evaluations. `Orbital.LeviRows`
  supplies the corresponding classes, measures and local solutions on each
  Levi row.
* A `ReferenceChart` for the same row matching satisfies `ProductTests`.
  This allows either rectangular tensors or squares with exchange symmetry
  in the projected stable space, as in `LocalReferenceProducts`.
* `Restriction` compares classes, extensions and factors for passage to
  constant terms. `ClassDescent` gives the translated class partitions,
  weights and level conditions for each ambient cut.

The criterion assumes these data. It does not construct an orbital atlas,
local solutions, or geometric operators for an arbitrary `LocalSystem`.
The degree and co-tempered hypotheses specify where the packet comparison
uses the identity.

## Source and normalization

Hiraga, *On functoriality of Zelevinski involutions* (2004), Theorem 1.5,
p. 1627, gives the endoscopic comparison with the split-rank sign in his
normalization. Xu, *On Mœglin's parametrization of Arthur packets for
p-adic quasisplit Sp(N) and SO(N)* (2017), Appendix A, pp. 946–948,
equations (A.1)–(A.3), gives the alternating-sum normalization, the
Jacquet comparison and the Levi sign count. Here the alternating signs
use the ranks of the cuts. There is no further global sign multiplying
the product. The packet application is the ECR2 step of Atobe–Gan–Ichino–
Kaletha–Mínguez–Shin, arXiv:2410.13504v3, proof of Theorem 5.4.1, p. 102.
The formulation in terms of the two test conventions, the atlas and
the geometric cut conditions is internal to these packet-table interfaces.
