# Compact-finite smooth functions on a finite family of compact norm-one quotients

The module `Langlands.Shimura.Unitary.HarrisUnitaryFiniteSmoothFamily` works with the
norm-one group `G¹ = HarrisUnitaryGroup n I d`, its complexified Lie algebra
`𝔤¹ = HarrisUnitaryLieAlgebra n I`, the real form `𝔤₀ = HarrisUnitaryLieModel n I d`, the
compact stabilizer `K_c = harrisUnitaryCompact n I d` and the Harish-Chandra pair
`harrisUnitaryStabilizerPair n I d` (written `P_c` below). The finite-product constructions
come from the module `Langlands.Representation.Archimedean.GKModulePi`. For a subgroup `Δ` of `G¹`,
`harrisUnitarySmoothQuotient n I d Δ` is the space of smooth complex functions on `Δ \ G¹`,
with right translation by `K_c` (`harrisUnitarySmoothCompactAction`) and the complexified
differential `harrisUnitarySmoothDifferential Δ`. All vector spaces are over `ℂ`.

## A generic lemma

- `sesqForm_sum_sq_selfAdjoint`: let `B` be a sesquilinear form (linear in the first
  argument, conjugate-linear in the second) on a complex vector space, and let `T_j`,
  `j ∈ J` finite, be operators with `B(T_j x, y) = −B(x, T_j y)`. Then `∑_j T_j²` is
  self-adjoint: `B((∑_j T_j²) x, y) = B(x, (∑_j T_j²) y)`. Each square satisfies
  `B(T_j T_j x, y) = −B(T_j x, T_j y) = B(x, T_j T_j y)`.

## One quotient

Fix a subgroup `Δ` of `G¹`.

- `harrisUnitaryFiniteSmooth Δ` is the subspace of smooth functions on `Δ \ G¹` that are
  `K_c`-finite: the span of the `K_c`-orbit of the function is finite-dimensional
  (`FiniteVectors.IsFiniteVector`). `mem_harrisUnitaryFiniteSmooth` restates membership.
- `harrisUnitaryFiniteSmooth_compact` and `harrisUnitaryFiniteSmooth_lie`: the subspace is
  stable under right translation by `K_c` and under the complexified differential. The second
  statement assumes `0 < n` and is the Library's `isFiniteVector_lie`.
- `harrisUnitaryFiniteSmoothCompactAction Δ` and `harrisUnitaryFiniteSmoothDifferential Δ hn`
  are the restrictions of the two actions to the subspace (`harrisUnitaryRestrictCompact` and
  `restrictLieAction`).
- `harrisUnitaryFiniteSmooth_isGKModule`: for `0 < n`, these restricted actions form a
  `(𝔤, K)`-module of `P_c` (`HarishChandraPair.IsGKModule`). This is the Library's
  `harrisUnitaryStabilizerPair_isGKModule_restrict` applied to the subspace of all
  `K_c`-finite functions.
- `harrisUnitaryFiniteSmoothInclusion Δ hn` is the inclusion of the subspace into all smooth
  functions, as a map commuting with both actions (`coefficientIntertwiners`).
- `harrisUnitaryQuotientHaarPairing_differential_real`: let `Δ` be discrete with compact
  quotient `Δ \ G¹`. For a real direction `Y ∈ 𝔤₀`, the complexified differential of `Y` is
  skew-adjoint for the Haar pairing `harrisUnitaryQuotientHaarPairing`. On a real direction
  the complexified differential is the real derivative of right translation
  (`harrisUnitarySmoothDifferential_real`), which is skew-adjoint by
  `harrisUnitaryQuotientHaarPairing_realRightAction`.

The module declares a local instance, `harrisUnitarySmoothSubmoduleAddCommGroup`, giving a
subspace of `harrisUnitarySmoothQuotient n I d Δ` its additive group structure
`Submodule.addCommGroup`. Instance search does not find this structure for a subspace of a
subspace, and it is needed for the endomorphism ring of `harrisUnitaryFiniteSmooth Δ`.

## A finite family of quotients

Let `Δ_i`, `i ∈ ι`, be a family of subgroups of `G¹`. The product `∀ i, (smooth functions on
Δ_i \ G¹)` carries the componentwise actions, built with `piRepresentation` and
`piLieAction`:

- `harrisUnitaryFamilyCompactAction Δ` and `harrisUnitaryFamilyDifferential Δ` on the
  product of the smooth function spaces;
- `harrisUnitaryFiniteFamilyCompactAction Δ` and `harrisUnitaryFiniteFamilyDifferential Δ hn`
  on the product of the `K_c`-finite subspaces.

Results:

- `harrisUnitaryFiniteFamily_isGKModule`: for finite `ι` and `0 < n`, the product of the
  `K_c`-finite subspaces is a `(𝔤, K)`-module of `P_c` (`IsGKModule.pi`).
- `harrisUnitaryFiniteFamilyInclusion Δ hn`: the componentwise inclusion into the product
  of the smooth function spaces, a map commuting with both actions.
  `harrisUnitaryFiniteFamilyInclusion_apply` gives its components, and
  `harrisUnitaryFiniteFamilyInclusion_injective` says it is injective.
- `mem_range_harrisUnitaryFiniteFamilyInclusion`: every `K_c`-finite vector of the product of
  the smooth function spaces lies in the image of the inclusion. Its components are
  `K_c`-finite (`IsFiniteVector.pi_apply`).

## The pairing and the compact Casimir operator

Now `ι` is a finite type, each `Δ_i` is discrete in `G¹`, and each quotient `Δ_i \ G¹` is
compact.

- `harrisUnitaryFiniteFamilyPairing Δ hΔ` is the sum over `i` of the Haar pairings of the
  components: `B(v, w) = ∑_i ⟨v_i, w_i⟩_{Δ_i}` on the product of the `K_c`-finite subspaces
  (`harrisUnitaryFiniteFamilyPairing_apply`).
- `harrisUnitaryFiniteFamilyPairing_definite`: `B(v, v) = 0` implies `v = 0`. Each diagonal
  term has nonnegative real part (`harrisUnitaryQuotientHaarPairing_re_nonneg`), so all real
  parts vanish, and a Haar pairing whose diagonal has zero real part vanishes only at `0`
  (`harrisUnitaryQuotientHaarPairing_eq_zero_of_re_eq_zero`).
- `harrisUnitaryFiniteFamilyPairing_compact`: `B` is invariant under `K_c`, termwise by
  `harrisUnitaryQuotientHaarPairing_compactAction`.
- `harrisUnitaryFiniteFamilyPairing_real`: for `Y ∈ 𝔤₀` and `0 < n`, the operator of `Y` is
  skew-adjoint for `B`, termwise by `harrisUnitaryQuotientHaarPairing_differential_real`.
- `harrisUnitaryFiniteFamilyPairing_lie`: for `0 < n` and every `X ∈ 𝔤¹` there are `X' ∈ 𝔤¹`
  and `c ∈ ℂ` with `B(X v, w) = B(v, X' w) + c B(v, w)` for all `v`, `w`. Write
  `X = Y − i Z` with real directions `Y`, `Z` (`exists_harrisUnitaryRealDirections`). Then
  `X' = −Y − i Z` and `c = 0` work, since `B` is conjugate-linear in the second argument.
- `harrisUnitaryFiniteFamilyCasimir Δ hn Y` is the operator `∑_j (Y_j)²` on the product of
  the `K_c`-finite subspaces, for finitely many real directions `Y_j ∈ 𝔤₀`, each acting
  through its image in `𝔤¹`.
- `harrisUnitaryFiniteFamilyCasimir_selfAdjoint`: this operator is self-adjoint for `B`
  (`sesqForm_sum_sq_selfAdjoint` and `harrisUnitaryFiniteFamilyPairing_real`).
- `harrisUnitaryFiniteFamilyCasimir_locallyFinite`: if every `Y_j` lies in the compact Lie
  algebra `harrisUnitaryCompactLie n I d`, then every vector of the product of the
  `K_c`-finite subspaces is killed by a monic polynomial in `∑_j (Y_j)²`. This is
  `IsGKModule.exists_monic_aeval_sum_sq_eq_zero` for the `(𝔤, K)`-module
  `harrisUnitaryFiniteFamily_isGKModule`, using the compatibility of `P_c`
  (`harrisUnitaryStabilizerPair_isCompatible`).

Together these give a definite `K_c`-invariant form on the product of the `K_c`-finite
subspaces, for which every Lie operator has an adjoint up to a scalar, and a self-adjoint
locally finite operator. These are the properties of a target module that an orthogonal
projection argument needs in order to split off a `(𝔤, K)`-submodule. When the `Y_j` form a
basis of the real compact Lie algebra that is orthonormal for a definite invariant form on
it, `∑_j (Y_j)²` is, up to sign, the Casimir operator of that form.

## Provenance

The construction is derived from the Library's smooth quotient functions, their Haar pairing
on compact quotients (`HarrisUnitaryQuotientHaarPairing`), and the `(𝔤, K)`-module structure
on `K_c`-finite subspaces (`HarrisUnitarySmoothDifferential`). Restricting to `K_c`-finite
vectors, taking finite products, summing the invariant pairings, and using that a sum of
squares of skew-adjoint operators is self-adjoint are standard steps. Passing to `K_c`-finite
vectors replaces the analytic spectral theory of the compact Casimir operator on `L²`: on
`K_c`-finite vectors that operator is locally finite for purely algebraic reasons.
