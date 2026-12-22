# `H¹(Γ, u) = 0` (Kaletha 2016, Theorem 3.1, first half)

Module: `Langlands.Endoscopy.Rigid.UFirstCohomology`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (source id `kaletha-rigid-inner-forms-2016`), Theorem 3.1 and its proof (printed
p. 571).

The theorem `Langlands.Endoscopy.Rigid.uFirstCohomologyVanishing` proves
`Langlands.Endoscopy.Rigid.UFirstCohomologyVanishingStatement` of
`Langlands/Endoscopy/Rigid/GerbeStatement.lean`: for fields `F` and `K` with `K` a separable
closure of `F` and a local invariant `inv : H²(Γ, Kˣ) → ℚ/ℤ` in the sense of `IsLocalInvariant`
(so `F` is a local field of characteristic zero), every continuous map `c : Γ → u(K)` of
`Γ = Gal(K/F)` into Kaletha's profinite group `u` (`U F K`, `Langlands.Endoscopy.Rigid.Gerbe`)
satisfying `c(στ) = c(σ) · σ(c(τ))` has the form `c(σ) = x⁻¹ · σ(x)` for some `x ∈ u(K)`.

## Proof

The theorem assembles three results of the modules it imports.

- `exists_eq_inv_mul_smul_of_transition` (`Langlands.Endoscopy.Rigid.GerbeLevels`, for `K/F`
  Galois): if every level `i` of `u` has a level `k ≥ i` such that the transition map
  `u_k(K) → u_i(K)` sends every locally constant `1`-cocycle to a coboundary, then every
  continuous `1`-cocycle `Γ → u(K)` is a coboundary. This is the compactness argument behind
  `H¹(Γ, u) = lim H¹(Γ, u_k)`.
- `exists_le_transitionU_eq_coboundary` (`Langlands.Endoscopy.Rigid.LevelVanishing`): given a
  level `i`, the existence of `n`-th roots in `K`, and a level `j ≥ i` of the same order `n`
  whose transition map sends `Γ`-invariant maps to `n`-th powers of `Γ`-invariant maps, it
  produces a level `k ≥ i` with the property required above (Hilbert 90 and Kummer theory).
  The roots come from `exists_pow_eq_of_isSepClosed` (`K` separably closed of characteristic
  zero).
- `exists_le_transitionMaps_eq_pow` (`Langlands.Endoscopy.Rigid.GerbeNormGroups`): for a local
  invariant `inv`, every level `i` has such a level `j` (local class field theory in the
  nonarchimedean case; `K/F` finite in the archimedean case).

The proof first records the instances these results need: `K/F` is Galois
(`IsSepClosure.isGalois`), `K` is separably closed (`IsSepClosure.sep_closed`), `F` has
characteristic zero (`charZero_of_isLocalInvariant`, `Langlands.Endoscopy.Rigid.LevelVanishing`)
and hence so does `K` (`charZero_of_injective_algebraMap`). It then applies
`exists_eq_inv_mul_smul_of_transition` to `c`, with the hypothesis on each level `i` supplied by
`exists_le_transitionU_eq_coboundary` applied to `exists_le_transitionMaps_eq_pow`.

Kaletha's proof follows the same outline: it reduces to the finite levels by
`H¹(Γ, u) = lim H¹(Γ, u_k)` (Neukirch–Schmidt–Wingberg, Corollary 2.7.6), chooses `j` with
`N_{E_j/E_l}(E_j^×) ⊆ E_l^{×n_l}` so that `H¹(Γ, R_j) → H¹(Γ, R_l)` vanishes by Shapiro's lemma,
and chooses `k` so that `H²(Γ, μ_{n_k}) → H²(Γ, μ_{n_j})` vanishes, chasing the exact sequence
`H¹(Γ, R_k) → H¹(Γ, u_k) → H²(Γ, μ_{n_k})`. The Library proof works with cocycles throughout:
Shapiro's lemma is made explicit, and instead of the second step
`Langlands.Endoscopy.Rigid.LevelCoboundary` lifts a cocycle of `u_k` to a cocycle of `R_j` at the
level `k = (N_j, n · [Γ : N_j])`, correcting the diagonal part by the norm map, Hilbert 90 and
Kummer theory. No second cohomology group enters the proof.
