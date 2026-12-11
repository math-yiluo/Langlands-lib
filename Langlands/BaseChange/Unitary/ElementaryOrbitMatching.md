# Matching orbit masses of the elementary functions at corresponding elements

This module proves the pointwise case of Proposition 3 of Labesse's paper.
Consider one ordinary class meeting `(K_F ∩ M_F) t` and the corresponding
twisted class meeting `(K_L ∩ M_L) u`. On both, the orbit mass sums of the
saturated cosets agree, for the centralizer measures that
`RegularStableMatching` transports from one Haar measure on the centralizer of
a regular semisimple `γ`.

The composite transport `elementaryTransport` of `ElementaryOrbitMass` is
analysed in the coefficient charts of the elementary Levi level.

- `elementaryTransport_spec` gives its effect on centralizers.
- `ambientChart_fixedL_eq` reads Kottwitz's relation between the fixed points in
  the charts.
- `ambientChart_conj`, `ambientChart_twistedConj_id` and
  `ambientChart_norm_twistedConj` read conjugation, conjugation back from
  `g⁻¹ y g` to `y`, and the norm of a twisted conjugate in a chart.
- `ambientChart_conj_chain` and `ambientChart_transport_eq` show that the
  conjugator obtained from the descent and Kottwitz's relation carries the
  chart of `γ` to the chart of the norm of the twisted conjugate.

`matrixUnit_elementaryTransport` concludes the following. Let `z` be an element
of the centralizer of `g⁻¹ m₀ t g` that is the conjugate by `hX` of an element
`b` of the commutant of `γ`. Then the transport carries `z` to the conjugate by
`hd` of the scalar extension of `b`. Two conjugators carrying the regular
semisimple `γ` to the same element agree on its commutant
(`units_conj_eq_of_commute_regular`), so the choices made along the way do not
matter.

`elementaryTransport_centralizer` follows from this. On centralizers, the
transport composed with the ordinary centralizer conjugation
`SimilitudeModel.centralizerConj` is the twisted centralizer conjugation
`UnramifiedSimilitudeDatum.twistedCentralizerConj`. These are the conjugations
that define the transported measures in `RegularStableMatching`. Here the
ordinary centralizer is identified with the twisted centralizer for the
identity twist, as in `SimilitudeRegularFundamentalLemma`.

`orbitMassSum_eq_of_correspondsThrough` is the resulting equality. Assume `m₀`
and `m₁` are integral, their fixed-point images correspond through `c`,
`x = g⁻¹ (m₀ t) g` and `δ = g'⁻¹ (m₁ u) σ(g')`. Equip the two centralizers with
the images of one right-invariant Haar measure `μ` on the centralizer of `γ`.
Then the orbit mass sum of the saturated cosets of `x` for the ordinary
elementary support equals that of `δ` for the twisted elementary support.
`orbitMassSum_map_eq` reduces this to `elementaryTransport_centralizer`.

The module declares a local instance, `subgroupBorelSpace`, giving subgroups of
a Borel group the Borel structure.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 521–522, Proposition
3 and its proof. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. **60** (1986), §1, printed pp. 240–241.
`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
