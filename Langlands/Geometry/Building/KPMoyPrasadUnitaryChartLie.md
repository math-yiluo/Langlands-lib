# Tangent coordinates of a Moy–Prasad unitary chart

For a valued unitary chart `Q` with `Q.IsMoyPrasadChart`, this module records the
basic facts used to evaluate the value `Q.moyPrasadLieValue hQ p` of
`Langlands.Geometry.Building.KPMoyPrasadRootComparison`.

- `root_isAffineHom`: the representative `Q.U` of the ordinary root group is affine
  over the base, because it is isomorphic to the generic fibre of a block model.
- `chartPairing`: the two weight-coordinate identities of a Moy–Prasad chart make the
  commutator cocycle of the Heisenberg normal form a bilinear pairing of the chart
  coordinates.
- `moyPrasadLieValue_eq_map`: unfolding the definition, the value of `p = (u, v)` is
  the image under `j_U` of the chart tangent with vector part `A u` and central part
  `B(v - λ u σ(u))`.
- `moyPrasadLieValue_eq_add`: for the central parameter `p₀` with second coordinate
  `v - λ u σ(u)`, additivity of chart tangents (`lieOf_add`) splits the value into the
  image of the tangent `(A u, 0)` and the image of the tangent `(0, B v₀)`.

The coordinate `v - λ u σ(u)` is the correction of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), (C.4.1) and Lemma C.4.2.
