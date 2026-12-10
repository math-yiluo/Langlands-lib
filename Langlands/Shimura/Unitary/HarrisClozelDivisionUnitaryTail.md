# The good tail of a regular twisted norm fibre over ℚ

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryTail` shows that the data of a
regular twisted norm fibre of the Harris division group and of the matching point of the rational
unitary group are unramified at almost all places. Outside a finite set of places of `ℚ`, the
components lie in the good levels and the twisted coset conditions for the good levels hold.
These are the conditions outside `T` in the global matching theorem
`divisionUnitaryOrbital_matching`
([`HarrisClozelDivisionUnitaryMatching`](HarrisClozelDivisionUnitaryMatching.md)).

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum ([`CMData`](CMData.md))
with `A` a central division algebra over `F`. `G_ℚ = divisionRationalGroup D` has the adelic
twist `θ = divisionRationalAdelicTwist D` and the local twists
`θ_i = divisionRationalLocalTwist D i`
([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)).
`G₀ = D.rationalUnitaryGroupScheme`, and `j` is the map `G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` induced by
`unitaryDivisionInclusion D`. The good levels are `divisionGoodLevels D i` and
`unitaryGoodLevels D i` ([`HarrisClozelUnitaryGoodLevels`](HarrisClozelUnitaryGoodLevels.md)).
`divisionBadPlaces D` is the finite set of places of `ℚ` made of the archimedean places and the
finite places that are not good for `D`
([`HarrisClozelDivisionAwayUnits`](HarrisClozelDivisionAwayUnits.md)). The point `1 ⊗ a` of
`G_ℚ(𝔸_ℚ)` is `divisionRationalAdelicPoint D a`
([`HarrisClozelAdelicFibreCentralizers`](HarrisClozelAdelicFibreCentralizers.md)).

## Definition

`IsDivisionUnitaryTail D y y' g T`, for `y, g ∈ G_ℚ(𝔸_ℚ)`, `y' ∈ G₀(𝔸_ℚ)` and a finite set `T`
of places of `ℚ`, states that at every place `i ∉ T`:

- `y_i ∈ divisionGoodLevels D i`;
- the twisted coset condition `IsTwistedCosetCondition θ_i y_i K_i` holds for the good level
  `K_i = divisionGoodLevels D i`;
- `y'_i ∈ unitaryGoodLevels D i`;
- the coset condition `IsTwistedCosetCondition id y'_i K'_i` holds for the good level
  `K'_i = unitaryGoodLevels D i`;
- `g_i ∈ divisionGoodLevels D i`.

This is word for word the hypothesis `htail` of `divisionUnitaryOrbital_matching`.

## Results

- `IsDivisionUnitaryTail.mono`: if the condition holds outside `T` and `T ⊆ T'`, it holds
  outside `T'`.
- `exists_finset_isDivisionUnitaryTail D hreg hy hy'`: let `a ∈ Aˣ` be regular
  (`JacquetLanglands.IsRegular F A a`, a separable reduced characteristic polynomial). Let
  `y ∈ G_ℚ(𝔸_ℚ)` satisfy `y θ(y) = 1 ⊗ a` (`hy`), and let `y' ∈ G₀(𝔸_ℚ)` and `g ∈ G_ℚ(𝔸_ℚ)`
  satisfy `j(y') = g⁻¹ (1 ⊗ a) g` (`hy'`). Then there is a finite set `T₀` of places of `ℚ`
  with `divisionBadPlaces D ⊆ T₀` such that `IsDivisionUnitaryTail D y y' g T` holds for every
  finite `T ⊇ T₀`.

## Proofs

`IsDivisionUnitaryTail.mono` is immediate from the definition.

For `exists_finset_isDivisionUnitaryTail`, the five conditions at a finite place `q` hold for
all but finitely many `q`:

- `y_q, y'_q, g_q` lie in the good levels by `eventually_atPlace_mem_divisionGoodLevels`
  ([`HarrisClozelDivisionFibreCoset`](HarrisClozelDivisionFibreCoset.md)) and
  `eventually_atPlace_mem_unitaryGoodLevels`.
- The twisted coset condition at `y_q` follows from
  `eventually_isTwistedCosetCondition_of_mul_localTwist D a hreg` (same module). Its hypotheses
  are `y_q` in the good level and `y_q θ_q(y_q) = 1 ⊗ a`, the component of `hy` at `q`
  (`atPlace_mul_divisionRationalLocalTwist`).
- The coset condition at `y'_q` follows from
  `eventually_isTwistedCosetCondition_unitaryGoodLevels D a hreg`
  ([`HarrisClozelUnitaryFibreCoset`](HarrisClozelUnitaryFibreCoset.md)). Its hypotheses are
  `y'_q` in the good level and the image of `y'_q` conjugate to `1 ⊗ a`, the component of `hy'`
  at `q` (`affinePointsTarget_atPlace_eq_conj`).

Let `B` be the finite set of finite places where one of the conditions fails. Then `T₀` is
`divisionBadPlaces D` together with the places in `B`. A place `i ∉ T ⊇ T₀` is not in
`divisionBadPlaces D`, so it is a finite place `q` (`exists_isDivisionGoodPlace_of_not_mem`),
and `q ∉ B`, so all five conditions hold at `i`.

## Scope

- The set `T₀` is not explicit. Unitarity of `a` is not needed.
- The module gives only the conditions outside `T`. It says nothing about the local matchings
  at the places of `T` that `divisionUnitaryOrbital_matching` also requires.

## Origin

In the proof of Clozel's Lemma 4.5 (Clozel 1991, §4.3, (4.10)–(4.11), printed p. 124), the test
function is a tensor product and the stable norm is regular elliptic. If its norm fibre is
nonempty, one fixes a reference representative `η⁰`. Equation (4.11) then writes the
obstruction-weighted sum over the stable norm fibre, the left side of (4.10), as a product of
two parts:

- the global factor `⟨obs(η⁰), κ⟩`;
- the product over all places of local sums of twisted orbital integrals over local classes
  `x_v`, each weighted by `⟨x_v, κ⟩`.

This module does not state (4.11). It concerns one individual orbit, that is, one fixed pair
`y, y'` and conjugator `g`. For the actual groups `G_ℚ` and `G₀`, the theorem supplies, at
every place outside `T₀`:

- membership of the two fixed orbit representatives in the good levels;
- the coset condition for each of the two representatives;
- membership of `g` in the good level of `G_ℚ`.

The good-level lemmas of the Library supply compactness, openness and stability under the
twist of these levels at those places. The theorem is derived from the Library's
place-by-place integrality and coset results for the good levels.

The theorem says nothing about measures. The local calculation is conditional on them: with
compatible ambient, centralizer and quotient measures, `twistedOrbitalIntegral_unit_of_coset`
evaluates the local twisted orbital integral of the indicator of the good level `U` as
`μ_G(U) / μ_C(C ∩ U)`, where `C` is the twisted centralizer. The module is thus a derived input
to the calculation for individual orbits.
