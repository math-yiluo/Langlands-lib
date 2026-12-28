# Geometric inputs to the comparison over a Laurent disc

`LaurentHalfReductionStatement` reduces `LaurentHalfStatement` of
`NgoRealizationSteps` to two geometric assertions. All three are internal
steps in relating the full Levi transfer identity to the nonstandard
fundamental lemma. The two inputs use the geometric frame of the given
étale torsor, with its prescribed Galois law.

* `LaurentPinnedStatement` asks for an unramified stable Lie family with
  the prescribed diagram at the full subset. The full row uses the ambient
  group itself as Levi, with the identity embedding up to transport by
  equality. Fix integral and generic Lie schemes for this row. For each
  integral regular parameter and chart, the toral lift must lie over a
  regular field parameter extending to the disc. For any twisted Weyl
  scheme, cameral torus there, identification with the section stabilizer
  and finiteness proof, the corresponding `LieSection.ofTangent` must
  admit a `PinnedOrbit` over the prescribed twist. The tangent vector is
  the image under the Levi embedding of the family's rational vector.
  The pinned description includes the characteristic map taking the
  section to that field parameter.
* `LaurentCameralStatement` starts with a regular field parameter, the
  indicated lift, and a torus whose absolute character coordinates give
  a `ToralChart` for the full subset. It asks for a cameral torus, a
  lattice chart at that lift and an isomorphism **from** the given torus
  **to** the cameral torus. Pullback along the inverse of the isomorphism
  takes the original character coordinates to the lattice chart.

These inputs concern the original family and geometric character lattices.
The conclusion allows arbitrary replacement of the family's quotient
measures. For every Haar measure used by the resulting family it specifies
both its pushforward to the cameral torus and the equality of the stable
value with the section integral times the half discriminant. The ordinary
class sum in `FullLeviUnitSumStatement` and its comparison with a section
in `LocalOrbitSectionStatement` explain the separation of the two inputs.
