# The adjoint property of the archimedean normalized operators from its two inputs

This module proves `AdjointReductionStatement` (module `AdjointInputs`):
`UnnormalizedAdjointStatement → UnitaryPairFactorConjugationStatement → AdjointStatement`.
`AdjointStatement` (module `Archimedean.Adjoint`) is the archimedean case of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.1 (4): the
adjoint of `N(σ, π, s)` for the Hermitian pairing built from invariant positive forms `h_i` on
the blocks is `N(σ⁻¹, σπ, −σs̄)`. The proof follows the argument that MW call immediate: the
identity holds for the unnormalized integrals, the normalizing factors of the two sides are
complex conjugate up to a sign, and the identity extends from a cone of parameters to all
points by holomorphy.

## Main results

- `MeromorphicFamily.chartNumerator_smul_of_num_smul`: for two presentations `P`, `Q` of
  families on `ℂ^{B.length}` with parameter map `id`, a relation `a • P.num t = b • Q.num t`
  implies `a • P.chartNumerator t (compactRestriction f) = b • Q.chartNumerator t (compactRestriction f)`
  for every `K`-finite `f` of any `I(π, s₀)`.
- `adjointFor_of_inputs S hunit hU hP : AdjointFor F S`. The hypotheses are
  `UnnormalizedAdjointFor F` (`hU`) and `UnitaryPairFactorConjugationFor F S` (`hP`) for the
  parameter system `S`, together with `hunit`: an invariant positive form on a block that is
  skew under `𝔤𝔩` makes the block unitarizable for `S`.
- `adjointReduction : AdjointReductionStatement`. This is `adjointFor_of_inputs` for
  `realParameterSystem` and `complexParameterSystem`. For both, `S.IsUnitarizable b` is by
  definition the existence of such a form (`IsRealUnitarizableGKModule`,
  `IsComplexUnitarizableGKModule`), so `hunit` holds.

## Proof

`chartNumerator_smul_of_num_smul`: replace `f` by `f' = changeExponents B π s₀ t f` in
`I(π, t)`, which has the same compact restriction (`compactRestriction_changeExponents`,
module `CompactWeights`). Apply the relation to `f'` and read it on compact restrictions with
`MeromorphicFamily.chart`.

`adjointFor_of_inputs`. The data of `AdjointFor` are the following:

- a normalized presentation `P` of `N(σ, π, ·)` regular at `s`, and a normalized presentation
  `P'` of `N(σ⁻¹, σπ, ·)` regular at `−σs̄`;
- the unnormalized presentations `P₀`, `P₀'` and block parameters `ds`, `ds'` from their
  definition, with cones `c₀`, `c₀'` on which `P₀`, `P₀'` give the intertwining integrals;
- the cleared relations `(n(t) P₀.den(t)) • P.num(t) = (P.den(t) d(t)) • P₀.num(t)`, where
  `n = normalizingNumerator S σ ds` and `d = normalizingDenominator S σ ds a`, and the same
  for `P'`, `P₀'` with `n'`, `d'` of `σ⁻¹` and `ds'`.

`hU` gives a cone `c_U` for the unnormalized adjoint identity. `Block.exists_centralSign`
(module `CentralSign`) gives scalars `c_i` by which `−1 ∈ K` acts on the `K`-finite vectors of
`π i`. Write `φ = compactRestriction f`, `ψ = compactRestriction g`, `θt = −σt̄`
(`reverseParameter`, module `AdjointTransport`) and

- `X(t) = ∫_K H(ψ(k), P.chartNumerator t φ k) dμ`, and `X₀` the same with `P₀`;
- `Y(t) = ∫_K H₀(reverseChart B σ (P'.chartNumerator (θt) ψ) k, φ(k)) dμ`, and `Y₀` the same
  with `P₀'`.

1. Relations between `X`, `X₀` and `Y`, `Y₀`. By `chartNumerator_smul_of_num_smul` and
   linearity of the integral,
   `n(t) P₀.den(t) X(t) = P.den(t) d(t) X₀(t)` for every `t`. Because `H₀` is
   conjugate-linear in its first argument,
   `conj(n'(θt) P₀'.den(θt)) Y(t) = conj(P'.den(θt) d'(θt)) Y₀(t)`.
2. `normalizingFactors_reverse_conj` (module `AdjointTransport`) gives `conj n'(θt) = n(t)` and
   `conj d'(θt) = ε d(t)`, with `ε = ∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}`.
3. The cone. Let `C = max(c₀, c₀', c_U)` and `t` with `C < Re(t_i − t_j)` for all
   `(i, j) ∈ inv(σ)`; by `reverseParameter_cone`, `θt` lies in the cone of `σ⁻¹`. Apply `hU` at
   `t` to the intertwining integrals `P₀.value t`, `P₀'.value (θt)` and to the vectors
   `f_t = changeExponents f ∈ I(π, t)`, `g_t = changeExponents g ∈ I(σπ, θt)`. These have the
   compact restrictions `φ` and `ψ`. The slice hypotheses of `hU` hold by
   `slice_mem_kFiniteLeviProduct` and `reverseChart_mem_kFiniteLeviProduct`. The slices of the
   images are `P₀.den(t)⁻¹ P₀.chartNumerator t φ k` (`MeromorphicFamily.compactRestriction_value`)
   and `P₀'.den(θt)⁻¹ reverseChart B σ (P₀'.chartNumerator (θt) ψ) k`
   (`slice_eq_reverseChart`). The slice of `f_t` at `w_{σ⁻¹} w_σ k` is `ε` times its slice at
   `k` (`slice_weylProduct_mul`, module `TitsSign`). So the unnormalized identity reads
   `P₀.den(t)⁻¹ X₀(t) = conj(P₀'.den(θt))⁻¹ ε Y₀(t)`, with both denominators nonzero.
4. Put `Φ(t) = conj(P'.den(θt)) X(t) − P.den(t) Y(t)`. On the cone, combining 1–3 and dividing
   by `P₀.den(t) conj(P₀'.den(θt)) ≠ 0` gives `n(t) Φ(t) = 0`.
5. The line `ℓ(z) = s + z v` with `v_i = σ(i)` (as a natural number). `θ(ℓ z) = M(z̄)` for an
   affine map `M`. The function `z ↦ X(ℓ z)` is entire by
   `MeromorphicFamily.differentiable_linearOn_chartNumerator`. Its integrals are linear on the
   span of the numerator charts because every chart `P.chartNumerator t φ` is the compact
   restriction of `P.num(t) f_t` (`MeromorphicFamily.chart`), whose pairings are integrable
   (`integrable_slice_pairing`). In the same way `z ↦ Y(ℓ z)` is `z ↦ conj(G(z̄))` for an entire
   `G`, hence entire (`differentiable_conj_conj`). The denominators are entire, so `Φ ∘ ℓ` is
   entire.
6. For `(i, j) ∈ inv(σ)`, `Re(ℓ(z)_i − ℓ(z)_j) = Re(s_i − s_j) + Re(z) (σ(i) − σ(j))` with
   `σ(i) − σ(j) ≥ 1`. So `ℓ(z)` lies in the cone when
   `Re z > R = |C| + ∑_{(i,j) ∈ inv(σ)} ‖s_i − s_j‖ + 1`.
7. `n(ℓ z)` is the product over `inv(σ)` of the reciprocal-entire `L`-factors at
   `1 + s_i − s_j + z (σ(i) − σ(j))`. Each factor is entire and not identically zero in `z`:
   its argument is a nonconstant affine function of `z`, and the factor has a nonzero value
   (`ReciprocalEntire.nonzero`). `eq_zero_of_prod_mul_eq_zero_on` (module `AdjointAnalytic`) on
   the half-plane `Re z > R` gives `Φ(s) = Φ(ℓ 0) = 0`.
8. At `s` the two sides of `AdjointFor` are `P.den(s)⁻¹ X(s)` and `conj(P'.den(θs))⁻¹ Y(s)`, by
   `MeromorphicFamily.compactRestriction_value` and `slice_eq_reverseChart`. Since
   `P.den(s) ≠ 0`, `P'.den(θs) ≠ 0` and `Φ(s) = 0`, they are equal.

The sign `ε` occurs on both sides of step 4 and cancels. In step 3 it comes from the Tits lifts
and in step 2 from the `ε`-factors.
