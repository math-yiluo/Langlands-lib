# The relative cohomology of `U(n - 1, 1) × ∏ U(n)` through its distinguished factor

Module `Langlands.Shimura.Unitary.HarrisUnitaryFactorCohomology`. Its general lemmas are in the
namespace `Langlands.Archimedean.HarishChandraPair` and the rest is in `Langlands.Shimura`.

The real unitary group of Harris's signature is the unitary group of
`σ = harrisArchimedeanInvolution n I d` (module `HarrisUnitaryArchimedeanPair`). Its pair is
`harrisUnitaryPair n I d`, with Lie algebra `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` and compact group
`K₀,∞ = harrisUnitaryK n I d`. The one-factor model `harrisUnitaryPair n Unit ()` is the pair of
the factor at the distinguished index `d` alone, with compact group `harrisUnitaryK n Unit ()`.

Matrix sizes. The definitions and theorems of this module hold for every `n : ℕ`. For `n ≥ 1`
the factor at `d` is `U(n - 1, 1)`, with compact group `U(n - 1) × U(1)` in the one-factor pair,
and the factors at `i ≠ d` are `U(n)`. The factor at `d` is noncompact for `n ≥ 2`. For `n = 1`
it is `U(0, 1) ≅ U(1)`, which is compact. At `n = 0` the matrix rings on `Fin 0` have one
element, so all the groups are trivial and the Lie algebras are zero (the convention of
`HarrisUnitaryArchimedeanPair.md`). The names `U(n - 1, 1)` and `U(n - 1) × U(1)` below refer to
`n ≥ 1`.

This module proves that the relative cohomology of the product pair with coefficients in any
compatible module `V` equals the relative cohomology of the one-factor pair with coefficients in
the subspace `V₀` of vectors on which the factors away from `d` act trivially.

This reduction comes before Clozel's archimedean conclusion. Proposition 4.11(ii) of Clozel
(1991), printed p. 129, asserts `ep(𝔤_v, K_v; τ_v ⊗ ξ_v) ≠ 0` at each real place `v`. Harris's
group has one distinguished real factor, which is noncompact for `n ≥ 2`, and the compact
factors at the other real places carry their coefficient systems. The theorem
`harrisFactorCohomologyEquiv` moves the cohomology of the product to the factor at `d`, where
Clozel's Euler–Poincaré argument for `U(p, q)` (Lemme 3.9 and Corollaire 3.11, printed p. 118)
applies.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`. Printed p. 129,
  Proposition 4.11(ii), as the use above.
- The relative cochain complex is `HarishChandraPair.cochains`, which follows the complex
  `Hom_K(Λ^q 𝔭, V)` of A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary
  Representations*, Princeton University Press (1995), source
  `knapp-vogan-1995-cohomological-induction`, SHA-256
  `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`, printed p. 165, (2.127a)
  (PDF page = printed page + 22). In the Library the cochains are
  alternating maps on `𝔤` that vanish when one argument lies in `𝔨`, satisfy the relative
  `𝔨`-condition and are `K`-equivariant.

The reduction is elementary and is not taken from either source. The proofs below are
self-contained, given the Library's relative cohomology (`HarishChandraPair`,
`RelativeCohomologyMaps`, `RelativeCohomologyFiniteVectors`, `RelativeCohomologyRestriction`).

## General lemmas on relative cohomology

In `Langlands.Archimedean.HarishChandraPair`, for a pair `P` with group `K` and complex Lie
algebra `L`:

- `exists_nontrivial_cohomology_of_sum_ne_zero`: for a finite set `s` of degrees, if
  `∑_{i ∈ s} (-1)^i dim H^i(P; V) ≠ 0` (dimensions as `Module.finrank`, so `0` for infinite
  dimension), then `H^i(P; V)` is nontrivial for some `i ∈ s`. If every `H^i` with `i ∈ s` were
  a subsingleton, every term would vanish.
- `cochain_eq_of_sub_mem`: a relative cochain takes the same value on two families of
  arguments that differ termwise by elements of `𝔨`. This is the argument of a private lemma of
  `RelativeCohomologyRestriction`, restated publicly. The proof changes one argument at a time,
  using multilinearity and the vanishing on `𝔨`.
- `exists_cochain_factor_of_values`, `cohomologyMap_bijective_of_values` and
  `cohomologyEquivOfValues`: let `ι : V' → V` be an injective coefficient intertwiner, and
  suppose every value of every relative cochain with coefficients in `V` lies in the image of
  `ι`. Then each such cochain is `ι` composed with a unique cochain with coefficients in `V'`,
  and `ι` induces a linear isomorphism `H^q(P; V') ≃ H^q(P; V)` in every degree. For
  surjectivity, a cocycle factors through `ι`, and its factor is a cocycle because `ι` is
  injective and commutes with the differential. For injectivity, a cocycle whose image is a
  coboundary `d h` has `h` factoring through `ι` as well. In degree `0` the coboundaries are zero
  and injectivity of `ι` suffices.

## The maps between the product and the factor at `d`

In `Langlands.Shimura`, with `n : ℕ`, `I` with decidable equality and `d : I`:

- `harrisFactorMatrixProjection` (`X ↦ X_d`) and `harrisFactorMatrixInclusion` (`X ↦ X` at `d`,
  `1` elsewhere) are monoid homomorphisms between `∏_{i ∈ I} M_n(ℂ)` and `Unit → M_n(ℂ)`.
- `harrisFactorProjection` and `harrisFactorInclusion` are the induced homomorphisms between
  the unitary groups of `harrisArchimedeanInvolution n I d` and
  `harrisArchimedeanInvolution n Unit ()`. The unitary condition is componentwise, and the
  component of `σ` at `d` is `signatureAdjoint n (n - 1)` in both involutions. A component `1`
  is unitary for every signature.
- `harrisFactorKProjection` and `harrisFactorKInclusion` restrict these maps to `K₀,∞` and
  `harrisUnitaryK n Unit ()` (`U(n - 1) × U(1)` for `n ≥ 1`). Both groups are defined by
  commuting at `d` with `signatureMatrix n (n - 1)`, which is `diag(1, …, 1, -1)` for
  `n ≥ 1`.
- `harrisFactorLieProjection` (`X ↦ X_d`) and `harrisFactorLieInclusion` (`X ↦ X` at `d`, `0`
  elsewhere) are Lie algebra homomorphisms between `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` and `𝔤𝔩_n(ℂ)`.
- `harrisFactorPairProjection` and `harrisFactorPairInclusion` package them as
  `RelativePairHom`s. The stabilizer algebra `𝔨` of either pair is defined by commuting at `d`
  with `signatureMatrix n (n - 1)`, so both maps preserve it. The adjoint actions are conjugation
  componentwise, so both maps intertwine them (`harrisFactorLieProjection_ad`,
  `harrisFactorLieInclusion_ad`).

The supporting lemmas are as follows. Projection after inclusion is the identity
(`harrisFactorLieProjection_inclusion`, `harrisFactorKProjection_inclusion`). An element with
component `0` at `d` lies in `𝔨` (`mem_harrisUnitaryKAlgebra_of_projection_eq_zero`).
`X - incl(proj X)` has component `0` at `d` (`harrisFactorLieProjection_sub_inclusion`). The
remaining lemmas compute values and inverses of included elements and the effect of elements of
`K₀,∞` with component `1` at `d`.

## The vectors on which the factors away from `d` act trivially

Let `(ρ, π)` be a module over `harrisUnitaryPair n I d`: `ρ` is a representation of `K₀,∞` and
`π` a Lie algebra homomorphism to `Module.End ℂ V`.

- `harrisFactorVectors n d ρ π` is the subspace `V₀` of vectors `v` with `ρ(k) v = v` for every
  `k ∈ K₀,∞` with component `1` at `d`, and `π(X) v = 0` for every `X` with component `0` at `d`.
- `cochain_apply_mem_harrisFactorVectors`: every value `c(x₁, …, x_q)` of a relative cochain
  `c` of `harrisUnitaryPair n I d` lies in `V₀`. If `k` has component `1` at `d`, then each
  `Ad(k) x_j - x_j` has component `0` at `d`, so it lies in `𝔨`. Equivariance and
  `cochain_eq_of_sub_mem` give `ρ(k) c(x) = c(Ad(k) x) = c(x)`. If `Y` has component `0` at
  `d`, then `Y ∈ 𝔨`, and the relative `𝔨`-condition gives
  `π(Y) c(x) = ∑_j c(x₁, …, [Y, x_j], …, x_q)`. Each `[Y, x_j]` has component `0` at `d`, so it
  lies in `𝔨`, and each term vanishes. This lemma does not need the compatibility below. Its
  group half is also `harrisUnitaryCochain_apply_fixed_of_distinguished_one` in the module
  `HarrisUnitaryRelativeTangent`, which deduces that the cohomology vanishes when no nonzero
  vector is fixed by the factors away from `d`
  (`subsingleton_harrisUnitaryCohomology_of_no_compact_invariants`).
  `harrisFactorCohomologyEquiv` below refines that vanishing to an isomorphism.

The remaining statements assume the compatibility `hcov`:
`ρ(k)(π(X) v) = π(Ad(k) X)(ρ(k) v)` for all `k`, `X` and `v`. This is the form used by
`HarishChandraPair.differential_apply_ad`.

- `harrisFactorVectors_rho_mem` and `harrisFactorVectors_pi_mem` prove that `V₀` is stable under
  `ρ` and `π`. Elements of `K₀,∞` with component `1` at `d` form a normal subgroup, and those
  of the Lie algebra with component `0` at `d` form an ideal. Compatibility moves `π` past `ρ`,
  and `π(Y)π(X) = π(X)π(Y) + π([Y, X])` moves `π(Y)` past `π(X)`.
- `harrisFactorVectorsK` and `harrisFactorVectorsLie` are the restricted actions of `K₀,∞` and
  `∏ 𝔤𝔩_n(ℂ)` on `V₀`. `harrisFactorVectorsUnitK` and `harrisFactorVectorsUnitLie` are their
  composites with the inclusions, a module over `harrisUnitaryPair n Unit ()`.
- `harrisFactorVectorsSubtype` is the inclusion `V₀ → V` as a coefficient intertwiner.

## The cohomology equivalence

`harrisFactorCohomologyEquiv n d hcov q` is a linear isomorphism
\[
H^q(\mathfrak{gl}_n(\mathbb C), K_1; V_0) \;\cong\;
H^q\Big(\prod_{i\in I}\mathfrak{gl}_n(\mathbb C), K_{0,\infty}; V\Big),
\]
where `K₁ = harrisUnitaryK n Unit ()` (`U(n - 1) × U(1)` for `n ≥ 1`), for every `n : ℕ` and
every degree `q`, between the relative cohomology of `harrisUnitaryPair n Unit ()` with
coefficients `(harrisFactorVectorsUnitK, harrisFactorVectorsUnitLie)` and the relative
cohomology of `harrisUnitaryPair n I d` with coefficients `(ρ, π)`. It is the composite of two
isomorphisms.

1. `cohomologyEquivOfSplitProjection` (module `RelativeCohomologyRestriction`), applied to the
   projection and the inclusion of pairs with the module `V₀` on both sides, identifies
   `H^q` of the one-factor pair with `H^q(harrisUnitaryPair n I d; V₀)`. It needs four facts.
   The projection is a left inverse of the inclusion on the Lie algebra. `X - incl(proj X)` lies
   in `𝔨`. On `V₀`, `ρ(k)` equals `ρ(incl(proj k))`, because the two elements differ by an
   element with component `1` at `d`. Likewise `π(X)` equals `π(incl(proj X))` on `V₀`.
2. `cohomologyEquivOfValues`, applied to `harrisFactorVectorsSubtype`, identifies
   `H^q(harrisUnitaryPair n I d; V₀)` with `H^q(harrisUnitaryPair n I d; V)`. The inclusion is
   injective, and every value of every cochain lies in `V₀` by
   `cochain_apply_mem_harrisFactorVectors`.

`nontrivial_cohomology_iff_harrisFactor` states the consequence that `H^q` of the product pair
with coefficients in `V` is nontrivial exactly when `H^q` of the one-factor pair with
coefficients in `V₀` is.

## Scope

The theorem applies to any module of the pair with compatible actions, in particular to the
tensor coefficients `ρ ⊗ ξ_K`, `π ⊗ 1 + 1 ⊗ ξ` of `HarishChandraPair.tensorCohomology` when both
factors are compatible. It does not identify `V₀` for such a tensor product. For `V = P ⊗ F` with
`F` a representation of the factors away from `d`, that identification is a statement about
invariants of those factors, which this module does not contain. No finiteness, admissibility or
irreducibility is assumed.
