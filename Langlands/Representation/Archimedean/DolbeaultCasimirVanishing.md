# Vanishing of the Dolbeault cohomology off the Casimir scalar: the proof

Lean module: `Langlands.Representation.Archimedean.DolbeaultCasimirVanishing`. It proves
`Langlands.Archimedean.dolbeaultCasimirVanishing : DolbeaultCasimirVanishingStatement`
(statement and notation in `DolbeaultCasimirVanishingStatement.md`). The input is the Casimir
homotopy `dolbeaultCasimirHomotopy` (module `DolbeaultCasimirHomotopy`): on cochains,
`d̄h + hd̄ = ½ (Ω_V ∘ · − · ∘ (Ω_𝔨 − Z)_E)`.

## Notation

`C^q = C^q(V; E)` is `dolbeaultCochains`, `d̄` is `dolbeaultDifferential` and `h` is
`dolbeaultHomotopy`. For an endomorphism `S` of `V` and an alternating map `c` with values in
`Hom(E, V)`, `S ∘ c` is `(LinearMap.llcomp ℂ E V V S).compAlternatingMap c`, that is
`Y ↦ S ∘ c(Y)`.

## Auxiliary results

- `sum_neg_one_pow_mul_finrank_eq_zero` (Euler characteristic of an exact complex). Let
  `C₀ → C₁ → ⋯` be finite-dimensional spaces with maps `d_q : C_q → C_{q+1}` such that `d₀` is
  injective, `ker d_{q+1} = im d_q` for every `q`, and `C_{N+1} = 0`. Then
  `Σ_{q ≤ N} (−1)^q dim C_q = 0`. By rank–nullity, `dim C_q = dim ker d_q + dim im d_q`;
  substituting `dim ker d_{q+1} = dim im d_q` and `dim ker d₀ = 0`, induction on `m` gives
  `Σ_{q ≤ m} (−1)^q dim C_q = (−1)^m dim im d_m`, and `im d_N ⊆ C_{N+1} = 0`. The hypothesis
  `ker d_{q+1} = im d_q` does not use `d ∘ d = 0` separately; it contains it.
- `HermitianGrading.compAlternatingMap_mem_dolbeaultCochains`: if `S ∈ End(V)` commutes with
  every `π(X)` and every `ρ(k)`, then `c ∈ C^q` implies `S ∘ c ∈ C^q`; both equivariance
  conditions of a cochain are preserved by postcomposition with `S`.
- `HermitianGrading.dolbeaultDifferential_compAlternatingMap`: if `S` commutes with every
  `π(X)`, then `d̄(S ∘ c) = S ∘ d̄c`, since `d̄` only postcomposes with operators `π(Y)`.
- `HermitianGrading.alternatingMap_eq_zero_of_finrank_lt`: if `𝔭⁻` is finite-dimensional, every
  alternating map of `dim 𝔭⁻ + 1` arguments on `𝔭⁻` is zero (its arguments are linearly
  dependent; `AlternatingMap.map_linearDependent`). So `C^{dim 𝔭⁻ + 1} = 0`.

## The proof

From `dolbeaultCasimirHomotopy` the proof takes: `d̄` and `h` preserve the cochains,
`d̄ ∘ d̄ = 0`, and, in the scalar case `(Ω_𝔨 − Z)_E = c_E · 1`, the identities
`(d̄h + hd̄)c = ½ T ∘ c` for `c ∈ C^{q+1}` and `h(d̄c) = ½ T ∘ c` for `c ∈ C^0`, where
`T = Ω_V − c_E`. (The naturality component of `dolbeaultCasimirHomotopy` is not used; the proof
instantiates it at `V` with `φ = id` only to fix its universe level.)

1. *`T` commutes with `𝔤` and `K`.* `Ω_V` commutes with every `π(X)` by
   `casimirOperator_commute` (module `WignerLemma`, from `hinv`). For `k ∈ K`, the covariance
   `ρ(k) π(X) = π(Ad(k) X) ρ(k)` gives `ρ(k) Ω_V v = Σᵢ π(Ad(k) aᵢ) π(Ad(k) bᵢ) ρ(k) v`, which
   equals `Ω_V ρ(k) v` by `hK`, transported through the bilinear map
   `(u, w) ↦ π(u) π(w) ρ(k) v` (`sum_bilin_ad_eq`, module `DolbeaultCasimirHomotopy`).
2. *The inverse.* `T` is bijective by hypothesis; `S = T⁻¹` (from `LinearEquiv.ofBijective`)
   also commutes with every `π(X)` and every `ρ(k)`, by injectivity of `T`.
3. *Degree `0`.* If `c ∈ C^0` and `d̄c = 0`, then `½ T ∘ c = h(d̄c) = 0`, so `T(c(e)) = 0` for
   every `e`, hence `c = 0` by injectivity of `T`.
4. *Degree `q + 1`.* If `z ∈ C^{q+1}` and `d̄z = 0`, put `z' = S ∘ z`. By the auxiliary results
   `z' ∈ C^{q+1}` and `d̄z' = S ∘ d̄z = 0`, so the homotopy identity reads
   `d̄(h z') = ½ T ∘ z' = ½ z`. Hence `z = d̄(2 h z')` with `2 h z' ∈ C^q`.
5. *Cohomology.* `dolbeaultCohomology q` is the quotient of the cocycles by the coboundaries;
   by step 3 (for `q = 0`, where every cocycle is `0`) and step 4 (for `q + 1`), every cocycle
   is a coboundary, so the quotient is a subsingleton
   (`Submodule.Quotient.subsingleton_iff`).
6. *Index.* Restrict `d̄` to maps `d_q : C^q → C^{q+1}`. Step 3 gives `ker d₀ = 0`; step 4 and
   `d̄ ∘ d̄ = 0` give `ker d_{q+1} = im d_q`; and `C^{dim 𝔭⁻ + 1} = 0`. If every `C^q` is
   finite-dimensional, `sum_neg_one_pow_mul_finrank_eq_zero` with `N = dim 𝔭⁻` shows that
   `dolbeaultIndex = Σ_{q ≤ dim 𝔭⁻} (−1)^q dim C^q` is `0`.

`𝔭⁻` is finite-dimensional because `𝔤` is (`[FiniteDimensional ℂ L]` in the statement).

## Relation to the literature

The argument is the standard one for a complex with a contracting homotopy up to an invertible
operator commuting with the differential: the cohomology vanishes, and the Euler
characteristic of a finite exact complex of finite-dimensional spaces is `0`. The literature
for the statement is cited in `DolbeaultCasimirVanishingStatement.md`.
