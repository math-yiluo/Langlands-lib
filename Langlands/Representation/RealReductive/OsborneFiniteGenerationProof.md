# Proof of Osborne's finite generation over the nilradical

This module proves `OsborneFiniteGenerationStatement` as `osborneFiniteGeneration`. Take a linear
real reductive group of inner type, a minimal parabolic pair `P` with split part `𝔞` and
nilradical `𝔫`, and an admissible `(𝔤_ℂ, K)`-module `X` that is finitely generated over `U(𝔤_ℂ)`.
Then `X` is finitely generated over `U(𝔫_ℂ)` (`GKModule.IsNilradicalFinitelyGenerated`).

`ParabolicPair.exists_moduleFiltration_succ_le_of_stable_submodule` gives the
degree filtration recurrence for a finite-dimensional subspace preserved by
`𝔨_ℂ` and `Z(𝔤_ℂ)`. When the subspace generates the module over `U(𝔤_ℂ)`,
`ParabolicPair.finite_nilradicalEnveloping_of_stable_generators` deduces finite
generation over `U(𝔫_ℂ)`.
The resulting finite generation over `U(𝔫_ℂ)` makes the quotient by
`ParabolicPair.nilradicalActionSpan` finite-dimensional. The images of the enveloping
generators span the quotient over `ℂ` since all `𝔫_ℂ` operators have zero image there
(`finite_lieCoinvariants`).

Source: N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, §3.7, Proposition 3.7.1
and Corollary 3.7.2, printed pp. 95–96; the result is due to M. S. Osborne. Wallach constructs
a finite-dimensional subspace `E` of `U(𝔤_ℂ)` with `U(𝔫_ℂ) E Z(𝔤_ℂ) U(𝔨_ℂ) = U(𝔤_ℂ)`. The proof
here follows the same mechanism: elements of `U(𝔤_ℂ)` are integral over `Z(𝔤_ℂ)` modulo `𝔨` and
`𝔫`. It argues on the associated graded of `X`, with the integrality relations of
`SymbolInvariantIntegrality` and the graded criterion of `EnvelopingModuleSymbolQuotient`.

## Route

1. **A generating subspace stable under `K` and the centre**
   (`GKModule.exists_center_stable_generates`). `GKModule.exists_subrepresentation_generates`
   gives a finite-dimensional `K`-stable subspace `W₀` generating `X`. Let `W` be the span of the
   vectors `z w` with `z ∈ Z(𝔤_ℂ)` and `w ∈ W₀`. It contains `W₀` (take `z = 1`), so it generates
   `X`; it is stable under `Z(𝔤_ℂ)`. It is `K`-stable because `k z w = Ad(k)(z) k w = z k w`
   (`rep_lift_eq`): in inner type `Ad(G)` fixes the centre (`innerTypeEnvelopingCenter`). It is
   finite-dimensional: for a basis `b_j` of `W₀`, `W` lies in the sum of the spaces
   `Z(𝔤_ℂ) b_j`, which are finite-dimensional because `X` is admissible
   (`isEnvelopingCenterFinite_of_admissible`).

2. **The associated graded.** Let `F_n = U_n(𝔤_ℂ) W` and let `gr X` be the associated graded,
   a finite module over `S(𝔤_ℂ)` (`finite_moduleSymmetricModule`).
   The generators from `𝔨_ℂ` act by zero because they preserve `W`
   (`moduleSymmetricAction_ι_eq_zero_of_stable`).
   Fix a basis `Y` of `𝔤` orthonormal for the trace form and adapted to `𝔨 ⊕ 𝔭`. The symbols
   `tr(Ω̂^m)`, `m ≥ 1`, act by zero
   (`GKModule.moduleSymmetricAction_symbolTracePower_eq_zero_of_stable`): `tr(Ω^m)` is central
   (`tracePowerElement_mem_envelopingCenter`), `W` is stable under it, so it maps each `F_n`
   into itself (`central_mem_moduleFiltration`), and
   `moduleSymmetricAction_trace_pow_eq_zero_of_mem` applies.

3. **The quotient by the symbols of `𝔫_ℂ`.** Let `Q` be the quotient of `gr X` by the
   `S(𝔤_ℂ)`-submodule `symbolSpan 𝔫_ℂ` spanned by the vectors `ŷ · g`, `y ∈ 𝔫_ℂ`. It is a finite
   module over the finitely generated algebra `S(𝔤_ℂ)` (`SymmetricAlgebra.equivMvPolynomial`),
   and every element acting by zero on `gr X` or with values in `symbolSpan 𝔫_ℂ` acts by zero on
   `Q`.

4. **Projection to `𝔞` on `Q`.** Let `h` be a basis of `𝔞` and `a` the basis dual to it for the
   restriction of the trace form `⟨x, y⟩ = tr(x† y) + tr(y† x)` to `𝔞`, which is positive
   definite (`involutionTraceForm_self_pos`). By the Iwasawa decomposition
   `𝔤 = 𝔨 + 𝔞 + 𝔫` (`ParabolicPair.exists_eq_add_add`), every `x ∈ 𝔤_ℂ` satisfies
   `x - ∑ᵢ ⟨hᵢ, x⟩ aᵢ ∈ 𝔨_ℂ + 𝔫_ℂ` (`ParabolicPair.sub_sum_mem`, from the real case
   `ParabolicPair.tmul_sub_sum_mem`). The reason is that `𝔞` is orthogonal to `𝔨`
   (`lieTraceForm_eq_zero_of_mem`, as `𝔞` consists of `†`-fixed vectors) and to `𝔫`
   (`ParabolicPair.involutionTraceForm_nilradical_leviLie`). Let `σ : ℂ[t₁, …, t_r] → S(𝔤_ℂ)`
   send `tᵢ` to `aᵢ`. Then `f` and `σ(f|_𝔞)` act equally on `Q` for every `f ∈ S(𝔤_ℂ)`, where
   `f|_𝔞 = symbolRestrict h f` is the restriction to `𝔞`. On generators this is the
   projection identity; induction over `S(𝔤_ℂ)` (`SymmetricAlgebra.induction`) gives the rest.

5. **Integrality and finite dimension.** For `f ∈ S(𝔤_ℂ)`,
   `RealReductiveGroup.exists_restrictedRelation` gives a monic relation
   `fⁿ + ∑ cᵢ(tr(Ω̂^{m+1})) fⁱ` whose restriction to `𝔞` vanishes. So this element acts by zero
   on `Q` by step 4. As the `tr(Ω̂^{m+1})` act by zero, `f` acts on `Q` by an operator integral
   over `ℂ` (`isIntegral_of_monicRelation`). Hence `Q` is finite-dimensional
   (`finiteDimensional_of_isIntegral_lsmul`).

6. **Finite generation.** By `exists_moduleFiltration_succ_le`, applied to the quotient map
   `gr X → Q`, there is `d` with `F_{m+1} ⊆ F_m + 𝔫_ℂ F_m` for all `m ≥ d`. Then
   `finite_of_moduleFiltration_succ_le` shows that `F_d`, a finite-dimensional space, generates
   `X` over `U(𝔫_ℂ)` (`GKModule.isNilradicalFinitelyGenerated`).

## Declarations

- `ParabolicPair.splitPartInclusion`: `𝔞 → 𝔤` as a real linear map.
- `ParabolicPair.tmul_sub_sum_mem`, `ParabolicPair.sub_sum_mem`: the projection identity of
  step 4.
- `GKModule.moduleSymmetricAction_symbolTracePower_eq_zero_of_stable`: step 2.
- `GKModule.exists_center_stable_generates`: step 1.
- `ParabolicPair.exists_moduleFiltration_succ_le_of_stable_submodule`: the recurrence
  \(F_{m+1}\subseteq F_m+\mathfrak n_{\mathbf C} F_m\) for all sufficiently large \(m\).
- `ParabolicPair.finite_nilradicalEnveloping_of_stable_generators`: finite generation
  from the recurrence in step 6.
- `ParabolicPair.finiteDimensional_nilradicalCoinvariants_of_stable_generators`: the dimension
  bound on `V / 𝔫_ℂ V`.
- `GKModule.isNilradicalFinitelyGenerated`: the theorem for one module.
- `osborneFiniteGeneration`: the Library statement `OsborneFiniteGenerationStatement`.
