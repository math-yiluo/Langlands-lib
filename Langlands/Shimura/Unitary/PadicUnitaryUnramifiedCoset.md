# Conjugation differences at unramified fixed places and the unitary coset condition

The module `Langlands.Shimura.Unitary.PadicUnitaryUnramifiedCoset` derives the hypothesis
`hfixed` of the `p`-adic unitary coset condition in
[`PadicUnitaryIntegralCoset`](PadicUnitaryIntegralCoset.md) from unramifiedness of the CM field
at `p`. At a conjugation-fixed place `q` above `p` it produces an integral `a ∈ O_q` with
`a - ā` a unit of `O_q`. As a corollary, the unitary integral coset condition holds at every
rational prime `p` at which `K` is unramified, for integral regular `γ`, provided the
transported involution preserves the integral order.

## Setting

`E` is a totally real number field and `K` a totally complex quadratic extension of `E`, a CM
field. `cmConjugation E K` is the nontrivial `E`-automorphism of `K` and `integerConjugation E K`
its restriction to `𝓞 K`, written `x ↦ x̄` (both in [`CMData`](CMData.md) and
[`KottwitzChart`](KottwitzChart.md)). For a prime `p` of `𝓞 ℚ`, `FinitePlacesAbove K p` is the
set of places of `K` above `p`, `placeConj p` the conjugation of these places, and
`IsUnramifiedAt p K` says that every place of `K` above `p` has ramification index `1` over
`𝓞 ℚ` ([`KottwitzChart`](KottwitzChart.md)). For a fixed place `q` (`placeConj p q = q`),
`completedConjTo q q e` is the conjugation of the completion `K_q`, written `a ↦ ā`
([`KottwitzCompletionConjugation`](KottwitzCompletionConjugation.md)), and `O_q` is the valuation
ring `q.1.adicCompletionIntegers K`. All declarations are in the namespace
`Langlands.Shimura.KottwitzUnramified`; the corollary is in its sub-namespace `PadicCharts`.

## The global step

`exists_sub_integerConjugation_not_mem Q he`: let `Q` be a prime of `𝓞 K` whose ramification
index over `𝓞 E` is `1` (`he`). Then some `x ∈ 𝓞 K` has `x - x̄ ∉ Q`.

Proof: suppose `x - x̄ ∈ Q` for all `x ∈ 𝓞 K`. Let `P = Q ∩ 𝓞 E` and `G = Gal(K/E)`, of order
`2`, acting on `𝓞 K`. Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn` (for the extension
`𝓞 E → 𝓞 K`, finite and flat, whose residue field extensions are finite, hence separable) gives
that the inertia group `Q.inertia G = {s ∈ G : s(x) - x ∈ Q for all x ∈ 𝓞 K}` has order
`Ideal.ramificationIdxIn P (𝓞 K)`, and `Ideal.ramificationIdxIn_eq_ramificationIdx` identifies
this number with the ramification index of `Q` over `P`, which is `1`. So the inertia group is
trivial (`Subgroup.eq_bot_of_card_eq`). On
the other hand `cmConjugation E K` acts on `𝓞 K` as `x ↦ x̄`, and
`x̄ - x = -(x - x̄) ∈ Q` for all `x`, so it lies in the inertia group (`Ideal.mem_inertia`).
Hence it is `1`, contradicting `cmConjugation_ne_one`.

## The local step

`exists_fixedPlace_sub_conj_unit q e he`: let `q` be a place of `K` above `p` fixed by
conjugation (`e`), with ramification index `1` over `𝓞 E` (`he`). Then there are `a, b ∈ O_q`
with `(a - ā) b = 1`.

Proof: take `x` from the global step for `Q = q` and `y = x - x̄`. The valuation of `K_q` on the
image of an integer `z ∈ 𝓞 K` is its `q`-adic valuation
(`HeightOneSpectrum.algebraMap_adicCompletion`, `valuedAdicCompletion_eq_valuation'`,
`valuation_of_algebraMap`). As `y ∉ q`, the valuation of `y` is `1`
(`intValuation_eq_one_iff_mem_primeCompl`). Let `a` be the image of `x` in `K_q`; it is integral
(`intValuation_le_one`). Since conjugation of `K_q` extends that of `K`
(`completedConjTo_algebraMap`), `a - ā` is the image of `y`, a nonzero element of valuation `1`.
Then `b = (a - ā)⁻¹` also has valuation `1`, so `b ∈ O_q` and `(a - ā) b = 1`.

## The fixed-place property

- `HasFixedPlaceUnitDifference E K p` (definition): for every place `q` of `K` above `p` with
  `placeConj p q = q`, there are `a, b ∈ O_q` with `(a - ā) b = 1`. This is the hypothesis
  `hfixed` of `isTwistedCosetCondition_padicUnitary_integral`.
- `hasFixedPlaceUnitDifference_of_isUnramifiedAt`: if `IsUnramifiedAt p K`, then
  `HasFixedPlaceUnitDifference E K p`. Each place above `p` has ramification index `1` over
  `𝓞 ℚ`, hence over `𝓞 E` (`ramificationIdx_under_eq_one` of
  [`KottwitzFixedPlaceNorm`](KottwitzFixedPlaceNorm.md), by multiplicativity of ramification
  indices in the tower `ℚ ⊆ E ⊆ K`); the local step applies.

## The unitary coset condition at unramified primes

`PadicCharts.isTwistedCosetCondition_padicUnitary_integral_of_isUnramifiedAt`: let `p` be a
rational prime, `v = rationalPrimePlace p`, `A` a `K`-algebra with a second-kind involution `σ`
(`SecondKindInvolution E K A`), `φ` a choice of matrix charts `K_w ⊗_K A ≅ M_n(K_w)` for the
places `w` above `p`, `M = ∏_{w | p} M_n(K_w)` and `ρ = padicMatrixInvolution σ φ` the involution
of `M` transported from `σ`, with unitary group `U` (as in
[`PadicUnitaryIntegralCoset`](PadicUnitaryIntegralCoset.md)). Assume

- `IsUnramifiedAt v K` (`hunr`), and
- `ρ` maps the product of the integral matrix rings `∏_w M_n(O_w)` into itself (`hstable`).

Then for `γ ∈ U` integral regular at every place above `p` (`IsIntegralRegular`), every `x ∈ U`
with `x⁻¹ γ x ∈ U ∩ integralMatrixUnits` is `c k` with `c ∈ U` commuting with `γ` and
`k ∈ U ∩ integralMatrixUnits`. This is the forward inclusion expressed by
`IsTwistedCosetCondition`, not an equality of sets. The proof is
`isTwistedCosetCondition_padicUnitary_integral` with `hfixed` supplied by
`hasFixedPlaceUnitDifference_of_isUnramifiedAt`.

## Scope

The stability `hstable` of the integral order under `ρ` remains a hypothesis; the module does
not derive it from the choice of charts. Only the conjugation-fixed places use unramifiedness:
at the other places above `p` the unit difference comes from exchanging the two places of a
conjugate pair (`exists_scalar_sub_involution_unit` in
[`PadicUnitaryIntegralCoset`](PadicUnitaryIntegralCoset.md)). The converse, that `hfixed` fails
when some fixed place is ramified over `E`, is not stated.

## Origin

The order of the inertia group of a prime in a Galois extension of Dedekind domains with
separable residue extension equals the ramification index: Serre, *Local Fields*, Chapter I, §7,
Proposition 21 a) and its Corollary, printed pp. 21–22 (`serre-1979-local-fields`). The Lean
proof uses Mathlib's form of this fact, `Ideal.card_inertia_eq_ramificationIdxIn`. The
consequence that an unramified quadratic extension of local fields has a unit `a - ā` is derived
here for the Library. The fixed-place witnesses supply the corresponding components of the
central scalar `τ` in [`PadicUnitaryIntegralCoset`](PadicUnitaryIntegralCoset.md), giving an
invertible difference `τ - ρ(τ)` when combined with the scalars at exchanged places. Under the
hypotheses of `isUnitNormSurjective_subalgebraCentralizer` in
[`UnitarySubalgebraCoset`](../../TraceFormula/UnitarySubalgebraCoset.md), each `ρ`-fixed unit of
the integral centralizer is then `ρ(w) w` for a unit `w` of that centralizer. For the field
`K_q` itself this is the classical statement that the norm of the unramified quadratic extension
`K_q / E_q`, where `E_q` is the completion of `E` at the place below `q` (the
conjugation-fixed subfield of `K_q`), maps the integral units of `K_q` onto the integral units
of `E_q` (Serre, *Local Fields*, Chapter V, §2, Proposition 3 and its Corollary, printed p. 82); the norm
does not reach the other units of `K_q`, since `z z̄` is fixed by the conjugation.
