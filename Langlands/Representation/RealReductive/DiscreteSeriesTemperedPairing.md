# The pairing of a discrete series with a tempered representation on `⁰G`

Module `Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing`.

The module proves the vanishing half of the pairing of discrete series coefficients with
tempered characters: if the integral `∫ b Θ` of the normalized inverse coefficient `b` of an
irreducible discrete series `π` against a regular character `Θ` of an irreducible tempered
`τ` with the same split character is nonzero, then `τ` is a discrete series
(`isDiscreteSeries_of_integral_ne_zero`). The main step is general: a nonzero invariant
pairing of two unitary irreducible admissible representations makes them unitarily
equivalent (`exists_linearIsometryEquiv_of_pairingForm_ne_zero`).

## Results

Pairings on a group `H` with a right invariant measure `μ`:

- `integral_eq_zero_of_hasDerivAt_mul_right`. If `F` and `D` are integrable, `D` is
  continuous and `D(g γ(t))` is the derivative of `s ↦ F(g γ(s))` at `t` for a continuous
  curve `γ`, then `∫ D dμ = 0` (`μ` right invariant and s-finite).
- `pairingIntegrand π τ x y u v g = ⟪x, π(g) y⟫ ⟪τ(g) u, v⟫`, with continuity
  (`continuous_inner_action_right`, `continuous_pairingIntegrand`), the identity
  `pairingIntegrand_mul_right` for `g ↦ g k`, and linearity in `y` and conjugate linearity in
  `u` (`pairingIntegrand_add_left`, `_smul_left`, `_add_mid`, `_smul_mid`).
- `integral_pairingIntegrand_action`. `∫ pairingIntegrand x (π(k) y) (τ(k) u) v = ∫
  pairingIntegrand x y u v` (right invariance).
- `integral_pairingIntegrand_add_eq_zero`. If `y'` and `u'` are derivatives of `y` and `u`
  along a curve `γ` in the weak sense (for every continuous functional `F`,
  `F(π(γ(s)) y)` has derivative `F(π(γ(t)) y')`), and the integrands are integrable, then
  `∫ pairingIntegrand x y' u v + ∫ pairingIntegrand x y u' v = 0`.
- `pairingForm ι₁ ι₂ x v μ hint`. For linear maps `ι₁ : V → π.Space`, `ι₂ : W → τ.Space`
  with all integrands integrable, the form `B(y, u) = ∫ pairingIntegrand x (ι₁ y) (ι₂ u) v`,
  linear in `y` and conjugate linear in `u` (`pairingForm_apply`).
- `integrable_mul_of_nu_ne_top_of_norm_le`. If `Ξ > 0`, `σ ≥ 0`, `Ξ² (1 + σ)^{-r}` is
  integrable, `f₁` is continuous with `ν_r(f₁) < ∞` and `f₂` is continuous with
  `‖f₂‖ ≤ C Ξ`, then `f₁ f₂` is integrable.

Harish-Chandra modules of a real reductive group `R`:

- `span_range_one_tmul_eq_top`. The elements `1 ⊗ Y`, `Y ∈ 𝔤`, span `𝔤_ℂ` over `ℂ`.
- `pairingForm_hcSubtype_kAction`, `pairingForm_hcSubtype_lie`. On the Harish-Chandra
  spaces, `B(ρπ(k) y, ρτ(k) u) = B(y, u)` and
  `B(dπ(1 ⊗ Y) y, u) + B(y, dτ(1 ⊗ Y) u) = 0`.
- `exists_linearIsometryEquiv_of_pairingForm_ne_zero`. Let `π` and `τ` be unitary,
  irreducible and admissible Hilbert representations of `G` with Harish-Chandra modules
  `(ρπ, dπ)` and `(ρτ, dτ)` (`IsHarishChandraModuleOf`), and `μ` right invariant and
  s-finite. If the pairing form of the Harish-Chandra spaces is defined and nonzero, there is
  a unitary `U : π.Space ≃ τ.Space` with `U π(g) = τ(g) U` for all `g ∈ G`.

Finite spans and `⁰G`:

- `exists_finiteDimensional_coefficients`. For a finite-dimensional subspace `W` and
  operators `A(g)`, the functions `g ↦ ⟪a, A(g) c⟫`, `a, c ∈ W`, lie in a finite-dimensional
  space.
- `action_action_inv`, `inner_action_inv_right`, `inner_action_inv_left`,
  `inner_action_inv_right_of_mem_maximalCompact`. For `π` unitary on `⁰G`,
  `⟪y, π(g)⁻¹ z⟫ = ⟪π(g) y, z⟫` for `g ∈ ⁰G` (in particular `g ∈ K`), and the symmetric
  identity.
- `finiteDimensional_span_translates_normalizedInverseCoefficient`. For `x` `K`-finite, the
  translates `g ↦ b(k₁ g k₂)`, `k₁, k₂ ∈ K`, of `b = R.normalizedInverseCoefficient π x d`
  span a finite-dimensional space.
- `integrable_pairingIntegrand_restrict`. Assume `DiscreteSeriesCoefficientDecayStatement`
  (S6.7) and `XiSquareWeightIntegrableStatement`. For `R` of inner type, a Haar measure `μ`
  on `⁰G`, an irreducible discrete series `π` with a continuous scalar `A_G`-character, `τ`
  with the `Ξ` bound (`IsTemperedXi`) and `K`-finite `x, y ∈ π`, `u, v ∈ τ`, the pairing
  integrand of the restrictions to `⁰G` is integrable.
- `integral_normalizedInverseCoefficient_mul_inner`. For `τ` unitary on `⁰G` and `R` of inner
  type, `∫ b(g) ⟪w, τ(g) w⟫ dμ = d ∫ ⟪x, π(g) x⟫ ⟪τ(g) w, w⟫ dμ`.
- `isDiscreteSeries_of_linearIsometryEquiv`. If `τ` is unitary on `⁰G` and unitarily
  equivalent on `⁰G` to a discrete series `π`, then `τ` is a discrete series.
- `isDiscreteSeries_of_integral_ne_zero`. Assume S6.7,
  `TemperedCharacterTraceOrderZeroStatement` and `XiSquareWeightIntegrableStatement`. Let `R`
  be of inner type, `dI` Iwasawa coordinates, `μ` a Haar measure on `⁰G`, `π` an irreducible
  discrete series with `A_G` acting by `(χ a)⁻¹`, `x`, `d` with
  `IsNormalizedInverseCoefficient`, and `τ` irreducible and tempered with the same
  `A_G`-action and a regular character function `Θ`. If `∫ b Θ dμ ≠ 0`, then `τ` is a
  discrete series.

## Proofs

`integral_eq_zero_of_hasDerivAt_mul_right` integrates the fundamental theorem of calculus
`F(g γ(1)) − F(g γ(0)) = ∫₀¹ D(g γ(t)) dt` over `g`. The left side integrates to `0` by right
invariance; Fubini (`integral_integral_swap`, with integrability on `μ × dt|_{(0,1]}` from
`integrable_prod_iff'`) and right invariance turn the right side into `∫ D dμ`.
`integral_pairingIntegrand_add_eq_zero` applies it to `F = pairingIntegrand x y u v`, whose
derivative along `γ` is the sum of the two integrands by the product rule and the weak
derivatives (inner products against fixed vectors are continuous functionals).
`integrable_mul_of_nu_ne_top_of_norm_le` is domination by `ν_r(f₁) C Ξ² (1 + σ)^{-r}`
(`HarishChandraSchwartz.norm_le_of_nu`).

The `K`-invariance of the pairing on Harish-Chandra spaces is
`integral_pairingIntegrand_action`, and the Lie invariance is
`integral_pairingIntegrand_add_eq_zero` along `γ(s) = exp(s Y)`, where the weak derivatives
come from `RealReductiveGroup.hasLieDerivativeFrechet_dπ`.

For `exists_linearIsometryEquiv_of_pairingForm_ne_zero`: the Harish-Chandra modules are
admissible and irreducible (module `ZeroGroupHarishChandraModule`). The inner products of `π`
and `τ` restricted to the Harish-Chandra spaces are invariant positive forms `b₁`, `b₂`
(`hilbertForm`), skew under `dπ(1 ⊗ Y)` and `dτ(1 ⊗ Y)`. Representability
(`InvariantPairing.exists_intertwiner_of_invariantPositiveForm`, module
`InvariantPairingRepresentability`) gives a `K`-equivariant `S` with `B(y, u) = b₂(u, S y)`.
The Lie invariance of `B` makes `S` intertwine `dπ(1 ⊗ Y)` and `dτ(1 ⊗ Y)`, hence `dπ` and
`dτ` (`span_range_one_tmul_eq_top`). `S ≠ 0` since `B ≠ 0`, so `S` is bijective by
irreducibility, and Schur's lemma for invariant forms
(`InvariantPairing.exists_pos_form_eq_of_intertwiner`) gives `b₂(S y, S y') = c b₁(y, y')`
with `c > 0`. Then `e₂ = S ∘ (c^{-1/2} ·)` is an isomorphism of `(𝔤, K)`-modules carrying
`b₂` to `b₁`, so `(τ, e₂)` and `(π, id)` are unitary globalizations of the same unitarizable,
admissible, finitely generated module (`IsUnitaryGlobalization'`, module
`HilbertRepresentationTransport`). Their uniqueness, from the Library theorem
`unitaryGlobalization` through `exists_linearIsometryEquiv_of_isUnitaryGlobalization'`,
gives `U`.

For `isDiscreteSeries_of_integral_ne_zero`: `τ` is admissible
(`RealReductiveGroup.isAdmissible_of_isIrreducible_of_scalar`) and satisfies the `Ξ` bound by
the Library theorem `temperedLpXi`. The function `b` is continuous, its `K × K`-translates span
a finite-dimensional space, and its order-zero seminorms are finite
(`nu_normalizedInverseCoefficient_lt_top`, module `DiscreteSeriesCoefficientBound`), so
`TemperedCharacterTraceOrderZeroStatement` writes `∫ b Θ = ∑ᵢ ∫ b(g) ⟪vᵢ, τ(g) vᵢ⟫` with
`K`-finite `vᵢ`. Some term is nonzero; by
`integral_normalizedInverseCoefficient_mul_inner` (inversion invariance of the Haar measure
of `⁰G` and unitarity of `τ` on `⁰G`), `∫ ⟪x, π(g) x⟫ ⟪τ(g) vᵢ, vᵢ⟫ ≠ 0`. On `⁰G`, with the
real reductive structure `R.zeroReductive hR`, the restrictions of `π` and `τ` are unitary,
irreducible (the split component acts by scalars) and admissible, `x` and `vᵢ` lie in their
Harish-Chandra spaces (`harishChandraSpace_eq_kFiniteVectors`,
`mem_kFiniteVectors_restrict_iff`), and the pairing integrands are integrable
(`integrable_pairingIntegrand_restrict`). The Haar measure of `⁰G` is right invariant
(`isMulRightInvariant_zeroGroup_haar`) and s-finite. The pairing form is nonzero at
`(x, vᵢ)`, so `exists_linearIsometryEquiv_of_pairingForm_ne_zero` gives a unitary
equivalence on `⁰G`, and `isDiscreteSeries_of_linearIsometryEquiv` concludes.

## Sources

The argument follows Harish-Chandra. In *Discrete series for semisimple Lie groups II*,
Acta Math. 116 (1966), Theorem 10, pp. 52–53, a `K`-finite coefficient of an irreducible
tempered unitary representation is bounded by `c Ξ (1 + σ)^m` for some `m ≥ 0`. The Lean
proof uses the stronger bound by a multiple of `Ξ` alone, `IsTemperedXi`, which it takes from
the Library theorem `temperedLpXi`. For irreducible admissible representations of a linear
connected reductive group with compact centre, the setting fixed in §VIII.7, printed p. 226,
of A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), the equivalence of the
`L^{2+ε}` condition with domination by multiples of the spherical function is Theorem 8.53
(a), (d), printed p. 260, of that book. Either bound makes the pairing with the rapidly
decreasing coefficients of a discrete series converge. A nonzero invariant pairing then
identifies the two irreducible modules, hence the representations, by N. R. Wallach, *Real
Reductive Groups I* (1988), Theorem 3.4.11, printed pp. 85–86. The Lean proof derives each
step from the statements and theorems named above.
