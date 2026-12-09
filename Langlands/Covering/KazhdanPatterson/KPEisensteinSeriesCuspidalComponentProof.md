# Vanishing of the non-Borel cuspidal components of Kazhdan–Patterson Eisenstein series

Module `Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesCuspidalComponentProof`, namespace
`Langlands.KazhdanPatterson`.

## Result

- `kpEisensteinSeriesCuspidalComponent : KPEisensteinSeriesCuspidalComponentStatement.{u, w}`.

A private local instance records that `kpLinearScheme K r` is locally of finite type over `K`,
from the smoothness of the general linear group scheme
(`Langlands.GroupScheme.isConnectedReductive_generalLinear`).

The statement `KPEisensteinSeriesCuspidalComponentStatement` is stated, with its relation to
Mœglin–Waldspurger II.1.7 and to Kazhdan–Patterson §II.1, in
`Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentReduction`. For the
Kazhdan–Patterson cover `E` of `GL_r(𝔸_K)` with projection `p` and rational lift `σ`, a section
`f ∈ 𝓕₀(ω)` with real exponent `l`, the flat family `F` through `f`, a parameter `ν` with
`IsKPEisensteinDominant (l + Re ν)` and a block shape `P ≠ singletons r`, it asserts
`KPHasVanishingCuspidalComponent … P (kpEisensteinSeries D σ (F ν))`: for every Haar measure `μ`
on `E`, every fundamental domain `F₀` of `σ(GL_r(K))` and every cuspidal test function `χ` along
`P` (`IsKPCuspidalTest`) such that `∫_{F₀} ht(p g)^N · ∑_{δ ∈ P(K) \ GL_r(K)} ‖χ (σ(δ) g)‖ dμ < ∞`
for every `N`, the product of the Eisenstein series `E_ν = kpEisensteinSeries D σ (F ν)` with the
pseudo-Eisenstein series `θ_χ = genuineEisensteinSeries σ P χ` is integrable on `F₀` with integral
zero. Here `ht` is the adelic matrix height `AdelicMatrixHeight.height K r`.

## Proof

The proof applies `setIntegral_genuineEisensteinSeries_mul_eq_zero`
(`Langlands.Covering.GenuineCuspidalPairingVanishing`) to `Φ = F ν`; by definition
`kpEisensteinSeries D σ (F ν) = genuineEisensteinSeries σ (singletons r) (F ν)`. Its hypotheses
are checked as follows.

1. *The cover.* `E` carries `D.adelicTopology` and the Borel σ-algebra. The projection is a finite
   central covering (`isFiniteCentralCovering_kpCoverProjection`), so `E` is second countable and
   locally compact; its kernel is central (`kpNumberFieldAdelicProjection_ker_commute`) and killed
   by `n` (`kpNumberFieldAdelicProjection_ker_pow`). The lift `σ` is injective (since
   `p ∘ σ` is the injective rational embedding) and its image is discrete
   (`rationalLift_discreteTopology`). The Haar measure `μ` is left invariant and, `E` being
   second countable and locally compact, s-finite. `exists_isCovolumeOneAdeleHaar` provides the
   covolume-one Haar measure on `𝔸_K`.
2. *The lifts of unipotent groups.* `U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` lifts
   the block radicals, and `l = borelUnipotentSplitting` lifts the upper unitriangular group:
   it is continuous (`continuous_borelUnipotentSplitting`, using that `p` is a local
   homeomorphism), agrees with `σ` on rational points (`borelUnipotentSplitting_rational`) and with
   `U.lift h` on every block radical (`borelUnipotentSplitting_block`).
3. *The function `Φ = F ν`.* Write `F = flatBorelFamily p f` (`IsFlatBorelFamily.eq_flatBorelFamily`).
   `F ν` is continuous (`continuous_flatBorelFamily`), left invariant under `σ(B(K))`
   (`flatBorelFamily_rational_borel_mul`, from `kpEisensteinSectionsBorelInvariance`), and left
   invariant under the image of `l`: `isBorelInducedLaw_of_isFlatBorelFamily` gives the invariance
   under the lifted block radicals, and `invariant_borelLift_of_block` (with
   `isCompatibleBorelLift_splitting`) extends it to the image of `l`.
4. *The test function `χ`.* `IsKPCuspidalTest` gives continuity, left invariance under `σ(P(K))`
   and under the `U.lift h X` lying over the unipotent radical of `P`. Since
   `P ≠ singletons r`, `exists_blockUnipotent_not_mem_unipotentSubgroup`
   (`Langlands.Group.GL.BorelParabolicOrbits`) provides `a + b = r` with `0 < a`, `0 < b` and a
   block radical element outside the unipotent radical of `P`, whose lift (by
   `IsUnipotentLift`) lies outside it too; the last clause of `IsKPCuspidalTest` then gives
   `blockUnipotentAverage (U.lift h) χ = 0`.
5. *The majorant of `E_ν`.* By `kpEisensteinSection_exists_norm_le_iwasawaWeight` and
   `HasKPEisensteinSphericalBound.flatBorelFamily`, there is `M > 0` with
   `‖F ν (x)‖ ≤ M · iwasawaWeight (l + Re ν + ρ) (p x)`. By `exists_iwasawaWeight_mul_le_height_pow`
   there are `d` and `M' > 0` with
   `iwasawaWeight s (γ h) ≤ M' · iwasawaWeight s (γ) · ht(h)^d`. With `p (σ(γ) g) = γ · p g` this
   gives, for every `g`,
   `∑_{γ ∈ B(K) \ GL_r(K)} ‖F ν (σ(γ) g)‖ ≤ C · ht(p g)^d`,
   `C = (∑_γ iwasawaWeight (l + Re ν + ρ) (γ)) · M · M'`, where the sum over `γ` converges by
   `adelicBorelWeight_summable` (whose hypothesis is `IsKPEisensteinDominant (l + Re ν)`). In
   particular the majorant is finite everywhere. The height is at least `1`
   (`AdelicMatrixHeight.one_le_height`, as `r ≥ a > 0`), so the bound is nonnegative.
6. *Finiteness.* Hence
   `∫_{F₀} (∑_γ ‖F ν (σ(γ) g)‖) · ∑_δ ‖χ (σ(δ) g)‖ dμ ≤ C · ∫_{F₀} ht(p g)^d · ∑_δ ‖χ (σ(δ) g)‖ dμ`,
   which is finite by the rapid decrease hypothesis with `N = d`.

`setIntegral_genuineEisensteinSeries_mul_eq_zero` then gives that `E_ν θ_χ` is integrable on
`F₀` with integral zero.

## Supporting modules

- `Langlands.Analysis.FundamentalDomainUnfolding`: unfolding of sums over cosets on fundamental
  domains, and vanishing by fibre averages.
- `Langlands.Group.GL.BorelParabolicOrbits`: the `P(K)`-orbits on `B(K) \ GL_r(K)`, block-increasing
  Bruhat representatives, cut pattern groups, and a block radical witnessing `P ≠ B`.
- `Langlands.Covering.GenuineCuspidalOrbitVanishing`: vanishing of each Bruhat orbit term.
- `Langlands.Covering.GenuineCuspidalPairingVanishing`: vanishing of the pairing of a Borel
  Eisenstein series with a pseudo-Eisenstein series on a cover.

The route follows the steps described under "Why the statement holds" in the Markdown of
`KPEisensteinJetCuspidalComponentReduction`, except in the second unfolding: instead of the group
`V_w = N_{B_M} ⋉ (N_P ∩ w⁻¹ B w)`, the fibre average is taken over the group of matrices with
entries only at the positions `(i, j)` with `i < a ≤ j` and `w i < w j`, for the block shape
`(a, b)` of step 4. Its average of `χ` is directly the average along the lifted `(a, b)` radical,
because the remaining entries of that radical lie in the unipotent radical of `P`.
