# Orbit masses of the elementary functions at corresponding elements

The module opens with shortcut instances: `SimilitudeModel.groupG` and
`SimilitudeModel.groupH` for the group structures of a similitude group and of
its ambient unit group. `twistedCentralizer.smulQuotient`,
`twistedCentralizer.mulActionQuotient`, `saturatedFixedCosets.mulAction` and
`twistedFixedCosets.mulAction` give the actions of a twisted centralizer on
left cosets, on saturated cosets and on fixed cosets. Each is defined by
`inferInstance`, so it agrees with the instance found by the general search. It
is declared with high priority, which keeps instance search on the concrete
similitude groups fast in this module and the modules importing it.

`twistedOrbitalIntegral_elementaryTest` computes the twisted orbital integral of
an elementary test function: the indicator of the `K`-saturation of
`(K ∩ M) t`, divided by `μ(K)`. Let the twisted centralizer of `δ` be closed and
let the Haar, centralizer and quotient measures be compatible. Then the integral
is the real orbit mass sum of the saturated cosets of `δ` for that set. The
factor `μ(K)` in `measure_saturatedPiece_eq` cancels the normalization of the
test function.

`units_conj_eq_of_commute_regular` is the version for invertible matrices of
`conj_eq_of_commute_regular`.

`leviKottwitzTransport` is the composite transport behind Proposition 3 of
Labesse's paper. It goes from the saturated cosets of a conjugate `g⁻¹ (m₀ t) g`
for the ordinary elementary set to the saturated cosets of a twisted conjugate
`g'⁻¹ (m₁ u) σ(g')` for the twisted elementary set. It composes the following
steps:

1. conjugation by `g` (`saturatedConjTransport`);
2. Labesse's descent to the ordinary Levi (`leviTransport`, inverted);
3. the presentation of the ordinary Levi as fixed points of the large group
   (`fixedCosetsMulEquivTransport`);
4. Kottwitz's fixed-point transport for a witness `c`
   (`KottwitzLevel.exists_actionTransport`);
5. the presentation and descent on the twisted side, and twisted conjugation
   by `g'`.

`leviKottwitzTransport_spec` describes its effect on centralizers: conjugation
by `g`, the fixed-point presentation, conjugation by `c`, and conjugation by
`g'⁻¹`. `elementaryTransport` specializes it to an elementary Levi level, with
Lemmas 1 and 2 (`leviDescent_base`, `leviDescent_upper`) as the descent
inputs.

`orbitMassSum_map_eq` compares orbit mass sums along a transport when both
measures are images of one measure `μ` on a group `C` under topological group
isomorphisms `Φ` and `Ψ` with `T.hom ∘ Φ = Ψ`. This is the form in which the
Haar measure of the centralizer of `γ` is transported to the two sides.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 521–522, proof of
Proposition 3. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. **60** (1986), §1, printed pp. 240–241.
`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
