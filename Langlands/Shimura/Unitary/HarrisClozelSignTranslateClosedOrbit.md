# Closed twisted orbits at sign translates of norm-one points

`twistedOrbitFunction_integrable_of_isClosed` in `Langlands.TraceFormula.TwistedOrbitHomeomorph` makes the twisted orbit function of a compactly supported continuous test integrable once the twisted orbit is closed. `HarrisClozelRationalClosedTwistedOrbit` proves this closedness at rational norm-one points `x` of the Harris division group. The sign comparison of `HarrisClozelSignOrbitalAverage` also evaluates orbital integrals at the sign translate `s · x`, where `s = divisionRegularNormSignUnit D δ w`. This module reduces closedness at `s · x` to closedness of one local twisted orbit: that of the component of `s · x` at the complex place `v` of `F`, in the group of points at `v`. The argument is derived and is not in Clozel's text. The division section takes `D : CentralSimpleUnitaryData E F A n`, whose definition requires `1 < n`.

Notation: `Gd` is the Harris division group, `AG` its adelic points, `Nd` the norm-one subgroup, and `θc` Clozel's involution `divisionAdelicInvolutionContinuous D` on `AG`. `TwistedOrbit θ r` is the set of `twistedConj θ y r = y⁻¹ * r * θ y`.

## Twisted orbits in a direct product

Let `d : G₁ × G₂ ≃ₜ* G` be an isomorphism of topological groups, `θ : G ≃ₜ* G`, and `θ₁ : G₁ →* G₁`, `θ₂ : G₂ →* G₂` with `θ (d p) = d (θ₁ p.1, θ₂ p.2)` for all `p`. Write `O₁` and `O₂` for the twisted orbits of `p.1` and `p.2`, as ranges of `a ↦ twistedConj θ₁ a p.1` and `b ↦ twistedConj θ₂ b p.2`.

- `twistedConj_mulEquiv_prod`: twisted conjugation of `d p` by `d q` is `d` of the componentwise twisted conjugations.
- `twistedOrbit_mulEquiv_prod`: `TwistedOrbit θ (d p) = d '' (O₁ ×ˢ O₂)`.
- `isClosed_twistedOrbit_mulEquiv_prod`: if `O₁` and `O₂` are closed, so is `TwistedOrbit θ (d p)`, since `d` is a homeomorphism.
- `isClosed_twistedOrbit_fst_of_mulEquiv_prod` and `isClosed_twistedOrbit_snd_of_mulEquiv_prod`: if `TwistedOrbit θ (d p)` is closed, so are `O₁` and `O₂`. Each factor orbit is the preimage of the full orbit under a continuous slice, `a ↦ d (a, p.2)` or `b ↦ d (p.1, b)`, because the other factor orbit contains the other component (twisted conjugation by `1`).

## The decomposition at a complex place

Let `v` be an infinite place of `F`, a complex place since `F` is totally complex. `placeProduct F Gd (.inl v)` decomposes `AG` as the points at `v` times the complement, the kernel of the projection to `v`. By `divisionAdelicInvolution_placeProduct`, `θc` acts on it as `divisionRealPlaceInvolution D v` on the first factor and `divisionRealComplementInvolution D v` on the second.

- `divisionPlaceTwistedOrbit D v y` (definition) is the local twisted orbit at `v` of `y : AG`: the range of `a ↦ twistedConj (divisionRealPlaceInvolution D v) a (atPlace F Gd (.inl v) y)` in the points at `v`.
- `twistedOrbit_divisionAdelic_placeProduct`: `TwistedOrbit θc y` is the image under the decomposition of the local twisted orbit at `v` times the twisted orbit of the complementary component of `y`.
- `isClosed_divisionPlaceTwistedOrbit` and `isClosed_divisionComplementTwistedOrbit`: if `TwistedOrbit θc y` is closed, then so are the local twisted orbit at `v` and the complementary twisted orbit.
- `isClosed_divisionTwistedOrbit_of_complement`: let `y, z : AG` have the same complementary component. If `TwistedOrbit θc y` and `divisionPlaceTwistedOrbit D v z` are closed, then `TwistedOrbit θc z` is closed.

## Sign translates

Here `δ : Aˣ` has regular twisted norm, `w` is an infinite place of the regular norm fixed field, and `hv` says that `v` lies above the restriction of `w` to `E`. By `divisionRegularNormSignUnit_mul_complement` (module `HarrisClozelSignPlaceComplement`), multiplication by the sign unit `s` does not change the complementary component.

- `isClosed_divisionTwistedOrbit_signTranslate`: for `x : Nd`, if `TwistedOrbit θc x` is closed and `divisionPlaceTwistedOrbit D v (s · x)` is closed, then `TwistedOrbit θc (s · x)` is closed.
- `isClosed_divisionTwistedOrbit_signTranslate_of_rational`: under `hdiv : D.IsDivision` and `hG : IsConnectedReductive Gd`, the same conclusion holds for every `x` in `rationalNormOneSubgroup F Gd` under the local hypothesis alone. The closedness of `TwistedOrbit θc x` is `isClosed_divisionTwistedOrbit_of_rational`.

## Scope

The closedness of the local twisted orbit at `v` remains a hypothesis here. This module does not prove it.
