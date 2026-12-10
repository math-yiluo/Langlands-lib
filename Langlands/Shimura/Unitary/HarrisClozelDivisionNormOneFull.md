# Full and norm-one twisted orbital integrals on the Harris division group

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionNormOneFull` compares two twisted
orbital integrals at a norm-one point `x` of the adelic Harris division group `G_d(𝔸_F)`:

- the integral of a compactly supported continuous test `f` on the full group;
- the integral on the norm-one subgroup of the average of `f` over the positive centre.

The full one is `2^{-r}` times the norm-one one, where `r` is the rank of the positive split
centre.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum ([`CMData`](CMData.md)),
and `G_d = divisionGroup` is the group of units of `A` over `F`. Its adelic points carry Clozel's
involution `θ = divisionAdelicInvolution D`. The norm-one subgroup `N_d = normOneSubgroup F G_d`
carries the restricted involution `θ_N = divisionNormOneInvolution D`.
`intrinsicNormOneDecomposition F G_d hG : A₀ × N_d ≃ G_d(𝔸_F)` writes the adelic group as the
positive centre `A₀` times the norm-one subgroup. `canonicalNormOneTest F G_d hG f` is the test
`m ↦ ∫_{A₀} f(a m) da` on `N_d`, for the Haar measure `intrinsicCentreHaarMeasure` on `A₀`.
`divisionNormOneCentralizerEquiv D hdiv hG x` identifies the twisted centralizer of `x` in `N_d`
with its twisted centralizer in `G_d(𝔸_F)`
([`HarrisClozelSignOrbitalAverage`](HarrisClozelSignOrbitalAverage.md)).

## Definition

`divisionPositiveCentreRank F A` is the number of coordinates of a splitting of the canonical
central torus of `G_d` (`divisionCanonicalTorus_isSplit`). Through `positiveLogCoordinateEquiv`,
the positive centre `A₀` is `ℝ^r` with `r = divisionPositiveCentreRank F A`.

## Results

- `divisionCanonicalTorus_isSplit`: the canonical central torus of `G_d` is split.
- `twistedOrbitalIntegral_eq_divisionCanonicalNormOne D hdiv hG x f μC ν hν μJ hE νN hνN hfx`.
  The data are:
  - `x ∈ N_d` and `f` a compactly supported continuous function on `G_d(𝔸_F)`;
  - right-invariant Haar measures `μC` on the twisted centralizer of `x` in `G_d(𝔸_F)` and `μJ`
    on its twisted centralizer in `N_d`, with `divisionNormOneCentralizerEquiv` carrying `μJ`
    to `μC` (`hE`);
  - quotient measures `ν` and `νN`, compatible with `(Haar, μC)` and with `(Haar, μJ)`;
  - the orbit function of `f` at `x` integrable for `ν` (`hfx`).

  Then, with `r = divisionPositiveCentreRank F A`,

  `TO_θ(x, ν, f) = 2^{-r} · TO_{θ_N}(x, νN, canonicalNormOneTest f)`.

  The ambient measures are the Haar measures `Measure.haar` of `G_d(𝔸_F)` and `N_d`.

## Proofs

The proof applies `twistedOrbitalIntegral_centralProduct_log`
([`TwistedOrbitalCentralProduct`](../../TraceFormula/TwistedOrbitalCentralProduct.md)) to the
central product `intrinsicNormOneDecomposition`. The inputs are:

- the involution inverts the centre factor
  (`divisionAdelicInvolution_intrinsicNormOneDecomposition`);
- `a⁻¹ a⁻¹ = 1` forces `a = 1` in `A₀`, because `A₀` has real logarithmic coordinates;
- the decomposition carries the product of `intrinsicCentreHaarMeasure` and the Haar measure of
  `N_d` to the Haar measure of `G_d(𝔸_F)` (`measurePreserving_intrinsicNormOneDecomposition`);
- the Haar measure of `G_d(𝔸_F)` is right invariant (`adelicHaarUnimodularity`).

The index set of the splitting has `divisionPositiveCentreRank F A` elements, which gives the
exponent.

## Scope

- The theorem does not prove the integrability of the orbit function or the existence of the
  quotient measures. These are hypotheses.
- Only norm-one points `x` are treated.

## Origin

Clozel's comparison (1991, §4.3, (4.11) and (4.14), printed pp. 124–125) uses twisted orbital
integrals on the full adelic division group. In the Library's canonical compact trace expansion, the test is first averaged over the
positive split centre, giving a test on the norm-one subgroup. That averaging is a Library
construction. This module derives the relation between the two kinds of twisted orbital
integrals from the Library's central product formula `twistedOrbitalIntegral_centralProduct_log`.
The factor `2^{-r}` comes from the squaring map `a ↦ a²` on `A₀ ≅ ℝ^r`. It enters because the
involution inverts the centre.
