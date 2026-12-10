# Integrability of the orbit functions at regular points

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.Integrability` proves
that the (twisted) orbital integrals entering
`Langlands.RealReductive.UnitaryEulerPoincareAssociationStatement` converge absolutely. This is
the content of the first two clauses of `ClozelRealPlace.IsAssociated`.

## Results

- `inverseUnitsContinuous σ`: the automorphism `θ(g) = σ(g)⁻¹` of `GL_n(ℂ)` as a continuous
  multiplicative equivalence.
- `integrable_twistedOrbitFunction σ h hc hs δ hr ν`: if the twisted norm `N δ` is regular, then
  for every continuous compactly supported `h` on `GL_n(ℂ)` the function
  `x ↦ h(x⁻¹ δ θ(x))` on the coset space of the twisted centralizer is integrable for every
  measure `ν` that is finite on compact sets.
- `isClosed_unitary σ`: the unitary group of `σ` is closed in `GL_n(ℂ)`.
- `isClosed_unitaryOrbit σ γ hr`: the conjugacy class in `U` of a point `γ` regular in `GL_n(ℂ)` is
  closed in `U`.
- `integrable_unitaryOrbitFunction σ h hc hs γ hr ν`: the same integrability statement for the
  orbit function `x ↦ h(x⁻¹ γ x)` on `U`.

## Proof

Both integrability results apply `twistedOrbitFunction_integrable_of_isClosed`
(`Langlands.TraceFormula.TwistedOrbitHomeomorph`): on a σ-compact locally compact group, the orbit
map from the coset space onto a closed orbit is a homeomorphism, so the orbit function of a
continuous compactly supported function is continuous with compact support on the coset space, and
hence integrable for a measure finite on compact sets. The closedness of the twisted orbit is
`isClosed_twistedOrbit_of_isRegular` (`Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed`).
For the unitary orbit, the group `U` is locally compact because it is closed in `GL_n(ℂ)`
(`isClosed_unitary`, the equalizer of the identity and the continuous map `g ↦ σ(g)⁻¹`), and it is
second countable as a subspace, hence σ-compact. Its closed orbits come from the multiplier level
`SimilitudeLevel σ 1 = {g : σ(g) g = 1}`: regularity of `γ` means that the characteristic
polynomial of `γ` is separable, and it annihilates `γ` by Cayley–Hamilton, so
`isClosed_unitaryOrbit_of_separable_complex` (`Langlands.Shimura.Unitary.ClosedUnitaryOrbit`) shows
that `{y ∈ SimilitudeLevel σ 1 : ∃ k ∈ U, k γ = y k}` is closed in `SimilitudeLevel σ 1`. The
`U`-orbit of `γ` in `U` is the preimage of this set under the continuous inclusion
`U → SimilitudeLevel σ 1`, and is therefore closed in `U`.

In the proof of `UnitaryEulerPoincareAssociationStatement` the measure `ν` is the quotient measure
of an `OrbitMeasures` structure; it is regular (`IsCompatible.regular`) and therefore finite on
compact sets.

## Sources

The argument is the item *Absolute convergence* of the derivation in the Markdown page of
`UnitaryEulerPoincareAssociationStatement`, whose local slice follows Wallach, *Real reductive
groups I* (1988), the proof of Lemma 2.3.1 (2), printed pp. 56–57. This module only combines the
Library results named above.
