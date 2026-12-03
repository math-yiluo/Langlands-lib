# Dual-identity data from a map on smooth functionals

The predicate `AverageTestDualIdentity` (module `StandardAverageTestFunctional`) asks for a
representation `σ` of the standard Levi points `M_J(F)`, a map `E : V → σ` and a set `S` of
smooth functionals on `σ` which separates the vectors of `σ` up to translation, such that each
`w ∈ S` has a basis member `K₁ ∈ B` for which the test functional `w ∘ E ∘ e_{K₁}`
(`averageTestFunctional`) reproduces the coefficient `w(σ(φ x) E v)` through `L`. This module
derives that predicate from a single nonzero functional `w`, a linear map `D` on smooth duals
with the invariance properties of the opposite-radical restriction, and one identity at a
compact open subgroup `Q` which need not belong to `B`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- The proof of V.1.1 (4), printed p. 292 (one-based PDF p. 58), computes the scalar in the
  Jacquet pairing with a dual section supported in `P'(Ū' ∩ K)`.

The source does not state these lemmas. They are the bookkeeping steps that pass from one
functional and one small compact open subgroup to the form required by
`AverageTestDualIdentity`.

## Separation

`exists_smoothDualPairing_ne_zero_of_isIrreducible`: let `σ` be an irreducible complex
representation of a topological group `H` on `W`, `w ≠ 0` a smooth functional on `σ` and
`y ≠ 0` a vector. Then `w(σ(m) y) ≠ 0` for some `m ∈ H`.

Proof: the vectors `y'` with `w(σ(m) y') = 0` for every `m` form a subrepresentation. By
irreducibility it is `0` or `W`. It contains `y ≠ 0`, so it is `W`, and then `w = 0` (take
`m = 1`), a contradiction.

## Averaging

Let `ρ` be a smooth representation of `H` and `e_K` the average over an open compact subgroup
`K` (`Compact.averageMap`).

- `averageMap_congr_subgroup`: `e_K` depends only on the subgroup `K`, not on the proof of its
  compactness.
- `averageMap_translate_of_normalizes`: if `p` normalizes `K`, then `e_K(ρ(p) v) = ρ(p) e_K(v)`.
  This is `Jacquet.averageMap_conj` with the conjugate subgroup equal to `K`.
- `mem_iff_conj_mem_of_subgroupOf_normal`: if `K₁ ≤ K0` and `K₁` is normal in `K0`, then every
  `p ∈ K0` normalizes `K₁`: `k ∈ K₁ ↔ p⁻¹ k p ∈ K₁`.

## The test functional of an open compact subgroup

`compactAverageTestFunctional σ E w Q hQc` is the linear form `v ↦ w(E(e_Q v))` on `V`, for a
smooth representation `σ` of `M_J(F)`, a linear map `E : V → σ`, a smooth functional `w` on `σ`
and an open compact subgroup `Q` of `G(F)`. It is a smooth functional on `ρ`, fixed by `Q`,
because `e_Q(ρ(k) v) = e_Q(v)` for `k ∈ Q` (`Compact.orbitMean_apply`).
`compactAverageTestFunctional_apply` records its value (by definition). It is the same
construction as `averageTestFunctional`, with an arbitrary open compact `Q` in place of a basis
member `K₁`.

## The transfer theorem

`averageTestDualIdentity_of_oppositeMap`: in the setting of `AverageTestDualIdentity` (a
compact open normal basis `B` of `K0`, a compatible standard split component `A` with
`standardComponentHom hA`, a smooth representation `ρ` of `G(F)` on `V`), let

- `σ` be an admissible irreducible smooth representation of `M_J(F)` on which `A(F)` acts by a
  unitary character;
- `E : V → σ` be surjective with `E(ρ(m u) x) = δ^{1/2}(m) σ(m) E(x)` for `m ∈ M_J(F)` and `u` in
  the unipotent radical `U_J(F)`, where `δ^{1/2}` is `standardHalfModulus`;
- `D : V^∨ → σ^∨` be a linear map between the smooth duals with `D(ρ^∨(ū) ℓ) = D(ℓ)` for `ū` in
  the opposite unipotent radical and `D(ρ^∨(m) ℓ) = c(m) σ^∨(m) D(ℓ)` for `m ∈ M_J(F)`, for a
  function `c` on `M_J(F)`;
- `g ≠ 0` and `D(ℓ)(σ(φ x) E(v)) = g L(v, ℓ, x)` for all `v`, `ℓ`, `x`;
- `w ≠ 0` a smooth functional on `σ`;
- `Q ≤ K0` an open compact subgroup each of whose points is a product `ū (m u')` with `ū` in the
  opposite radical, `m ∈ Q ∩ M_J(F)`, `u' ∈ U_J(F)` and `m u' ∈ Q`, and with
  `δ^{1/2}(m) = 1 = c(m)` for `m ∈ Q ∩ M_J(F)`;
- `ℓ_Q` a smooth functional on `ρ` with `ℓ_Q(v) = w(E(e_Q v))` and
  `D(ℓ_Q)(E v) = g w(E v)` for every `v`.

Then `AverageTestDualIdentity hB hA ρ hρ φ L` holds, with this `σ`, this `E` and `S = {w}`.

Proof.

1. `D(ℓ_Q) = g w`, because `E` is surjective.
2. `ℓ_Q` is fixed by `Q`. For `m ∈ Q ∩ M_J(F)`, Levi covariance with `c(m) = 1` gives
   `g σ^∨(m) w = D(ρ^∨(m) ℓ_Q) = D(ℓ_Q) = g w`, so `w` is fixed by `Q ∩ M_J(F)`.
3. Since `B` is a neighbourhood basis of the identity, some `K₁ ∈ B` lies in `Q`. It is normal in
   `K0 ⊇ Q`, so each point of `Q` normalizes `K₁` and commutes with `e_{K₁}`.
4. Let `ℓ₁ = w ∘ E ∘ e_{K₁}`. For `m u' ∈ Q` as above, `ρ^∨(m u') ℓ₁ = ℓ₁`: write
   `(m u')⁻¹ = m⁻¹ (m u'⁻¹ m⁻¹)` with `m u'⁻¹ m⁻¹ ∈ U_J(F)` (the Levi normalizes the radical),
   apply the covariance of `E` with `δ^{1/2}(m⁻¹) = 1`, and use that `w` is fixed by `m`.
5. With the factorization of the points of `Q` and the invariance of `D` under the opposite
   radical, `D(ρ^∨(k) ℓ₁) = D(ℓ₁)` for every `k ∈ Q`. Hence `D(e_Q ℓ₁) = D(ℓ₁)` by
   `map_averageMap_of_forall_eq`.
6. `e_Q ℓ₁ = ℓ_Q`: both are fixed by `Q`, so their values at `v` are their values at `e_Q v`
   (`smoothDualPairing_averageMap`), and `e_{K₁}` fixes `e_Q v` because `K₁ ≤ Q`.
7. Therefore `D(ℓ₁) = g w`. The coefficient identity at `ℓ₁` gives
   `g w(σ(φ x) E v) = g L(v, ℓ₁, x)`, and `g ≠ 0` gives the required identity
   `L(v, ℓ₁, x) = w(σ(φ x) E v)`. The vanishing of `L(v, ·, ·)` when `E v = 0` follows from the
   coefficient identity in the same way, and `S = {w}` separates by
   `exists_smoothDualPairing_ne_zero_of_isIrreducible`. The conditions on `K₁ ∩ M_J(F)` follow
   from those on `Q ∩ M_J(F)`.
