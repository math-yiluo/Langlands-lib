# Associated Haar measures in the regular unitary charts

The reference unitary point `gamma` is regular when the characteristic polynomial of
`chartUnit c gamma` is separable at every place of \(K\) above \(p\).
`UnitaryCentralizer` is the ordinary centralizer, expressed as the twisted centralizer
for the identity automorphism.

## Normalization

The associated measure predicates use the tangent basis and positive scale of
`UnitaryTangentVolume gamma`. A basis of the target centralizer is compared with the
reference basis after extending scalars to \(\overline{\mathbf Q}_p\), conjugating to
the reference element, and projecting to a CM-type summand. A change of basis of
determinant one matches the top exterior powers. The volume is then fixed by
assigning the Cayley image of the tangent coordinate box \((p^m\mathbf Z_p)^d\)
the mass \(\mathrm{scale}\,p^{-md}\) for all sufficiently large \(m\), where \(d\) is
the dimension of the reference tangent space.
[Unitary spherical fundamental lemma, § Centralizers, measures and signs](UnitarySphericalFundamentalLemma.md#centralizers-measures-and-signs)

The determinant condition is the tangent-space comparison underlying transport
of Haar measures by invariant top-degree differentials. Kottwitz describes this
normalization for inner forms in his quaternion algebra example.
Source `kottwitz-1983-sign-changes`, SHA-256
`9bdbf64858d46793ef9177c0ff542c78c885d4f5519d8dd742fe7418aea3980c`.
[Kottwitz, *Sign changes in harmonic analysis on reductive groups*, printed p. 290](https://doi.org/10.1090/S0002-9947-1983-0697075-6)

## Uniqueness and transport

- `AssociatedUnitaryHaarUnique` asserts uniqueness for
  `UnitaryTangentVolume.AssociatedUnitaryHaar` on the ordinary centralizer of
  every stably conjugate unitary point.
- `AssociatedLinearHaarUnique` asserts uniqueness for
  `UnitaryTangentVolume.AssociatedLinearHaar` on the twisted centralizer of
  every point whose norm matches the reference point.
- `ExistsTransportedHaarOfRegular` asserts existence of an associated measure
  on the reference centralizer and a chart conjugator \(h\) from the reference
  chart point to each ordinary target and each matching twisted norm. For every
  such \(h\), a continuous multiplicative equivalence acts in the ambient chart
  by \(g\mapsto hgh^{-1}\). In the ordinary case the embedding by `chartUnit`
  identifies the target centralizer with its image equipped with the subspace topology.
  In the twisted case the target is the twisted centralizer in the linear
  chart group. In each case the pushforward of the reference measure is
  associated, and every associated measure equals that pushforward.

Kottwitz uses compatible centralizer Haar measures in ordinary and twisted stable
orbital integrals and identifies the ordinary-to-twisted measure comparison with
transport through a conjugation isomorphism. The chart statements express this
comparison for regular points. Separability makes the ambient matrix centralizers
commutative, so two chart conjugators to the same target induce the same
conjugation on the reference centralizer.
Source `kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
[Kottwitz, *Base change for unit elements of Hecke algebras*, printed pp. 238–239 and 243–244](https://www.numdam.org/item/CM_1986__60_2_237_0/)
