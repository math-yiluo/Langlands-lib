# Lattice facts for the comparison of normalized transfer factors

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`), §4.2, the proof of the equality of transfer
factors on arXiv pp. 15–16, which uses the homomorphism (4.7) and Proposition 3.3. The module
proves the facts about cocharacter lattices that this argument needs. For a cocharacter
`y ∈ X_*(S)` of a torus with Newton point in `X_*(C) ⊗ ℚ`, they produce the integers `k`, `μ`
and the element `ȳ = q_*(y - N^⋄(y)) ∈ X_*(S̄)` that `IsIsocrystalImage` takes as input. They
also give the projection `X_*(T) → π₁(H)` of a maximal torus. The notions are those of
`Langlands.Endoscopy.Rigid.IsocrystalTorus` (`SplitsAt`, `cocharacterNorm`),
`Langlands.Endoscopy.Rigid.Isocrystal` (`DPoints`, `phiToD`),
`Langlands.Endoscopy.Rigid.TateNakayama` (`Ylat`, `latticeMap`, `augmentationImage`,
`YbarPlus`, `TorusObject.IsValid`) and `Langlands.Endoscopy.Rigid.TransferFactor`
(`IsTorusProjection`).

Throughout, `N` is an open normal subgroup of `Γ = Gal(K/F)`, i.e. the level of the finite
Galois extension `E = K^N` with `[E : F] = [Γ : N]`.

## `exists_splitsAt`

Every torus `S` over `F` is split by a finite Galois level: there is an open normal subgroup
`N` of `Γ` acting trivially on `X_*(S)` (`SplitsAt S N`).

Proof: `torusLatticeGaloisContinuity` gives a finite extension `L/F` inside `K` whose fixing
subgroup acts trivially on `X_*(S_K)`. That subgroup is open, and
`IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one` gives an open normal
subgroup `N` inside it.

## `exists_nsmul_eq_of_eval_roots`

Let `F` have characteristic `0` and `K` be a separable closure of `F`. If a cocharacter
`ν ∈ X_*(T)` of a torus is trivial on the `n`-th roots of unity of `K` (`n > 0`), then
`ν = n ν'` for some `ν' ∈ X_*(T)`.

Proof: `K` is algebraically closed of characteristic `0`, so it contains a primitive `n`-th root
of unity `ζ`, and `T_K` is split. For every character `χ`, `χ(ν(ζ)) = ζ^{⟨χ, ν⟩} = 1`
(`CocharacterUniformizer.rationalCharacterEval_cocharacterPoints`), hence `n ∣ ⟨χ, ν⟩`. The
functional `χ ↦ ⟨χ, ν⟩ / n` is ℤ-linear. Its preimage under the duality
`cocharacterDualEquiv` of the split torus is the required `ν'`.

## `exists_nsmul_eq_of_dPoints_eval`

Let `a, b ∈ X_*(S)` and `N`, `M` be two levels. If `a(x_N) = b(x_M)` for every `x ∈ 𝔻(K)`,
then `k a = m b` for natural numbers `k ≠ 0` and `m`. Two descriptions of the restriction of a
basic cocycle to `𝔻` thus have proportional Newton cocharacters.

Proof: take `L = N ⊓ M`, `k = [N : L]`, `m = [M : L]`. The compatibility of the components of
`x ∈ 𝔻(K)` turns the hypothesis into `(k a)(x_L) = (m b)(x_L)` for all `x`, and
`dPoints_eval_ext` at the level `L` gives `k a = m b`. The relative index `k` is nonzero
because `[Γ : L] = k [Γ : N]` is finite.

## `latticeMap_index_sub_norm_mem` and `ybarPlus_mk_mem_torsion`

`latticeMap q` commutes with the Galois action on cocharacters (`latticeMap_torusAction` of
`Langlands.Endoscopy.Rigid.TorusLevelEvaluation`). Hence
`q_*([Γ : N] y - N_{E/F}(y)) = Σ_τ q_*(y - τ y)` lies in the augmentation submodule
`I X_*(S)` mapped to `X_*(S̄)` (`augmentationImage q`). Consequently, if
`[Γ : N] ȳ = q_*([Γ : N] y - N_{E/F}(y))`, then the class of `ȳ` in
`Ȳ_+ = X_*(S̄)/q_*(I X_*(S))` is killed by `[Γ : N]`. It is therefore torsion, and so an
element of `Ȳ_{+,tor}`.

## `levelCharacter_levelDelta` and `exists_phiToD_eq`

Assume every level projection `u → u_{E/F,[E:F]}` is surjective. Then every `[Γ : N]`-th root
of unity `ζ ∈ K` is the level-`N` component `φ(x)_N` of the image `φ(x) ∈ 𝔻(K)` of some
`x ∈ u`.

Proof: let `δ_e(ζ⁻¹)` be the element of `u_{E/F,[E:F]}` concentrated at the identity coset
with value `ζ⁻¹`. The norm character sends it to `ζ⁻¹` (`levelCharacter_levelDelta`). Lift it
to `x ∈ u`. The level-`N` component of `φ(x)` is the inverse of the norm character of the
level-`N` projection of `x`, so `φ(x)_N = ζ`.

## `exists_ybar`

Let `[Z → S]` be a valid object of `𝒯` with quotient `q : S → S̄`, and `y ∈ X_*(S)`. Suppose
the norm `N_{E/F}(y)` evaluated at `φ(x)_N` lies in `Z(K)` for all `x ∈ u`. Then there is
`ȳ ∈ X_*(S̄)` with `[Γ : N] ȳ = q_*([Γ : N] y - N_{E/F}(y))`, i.e. `ȳ = q_*(y - N^⋄(y))`
with `N^⋄ = [E : F]⁻¹ N_{E/F}`. This is the element `ȳ` of (4.7).

Proof: by `exists_phiToD_eq`, every `[Γ : N]`-th root of unity is some `φ(x)_N`, and
`ker(q) = Z` on `K`-points (`TorusObject.IsValid.ker`). So `q_*(N_{E/F}(y))` kills the
`[Γ : N]`-th roots of unity, and `exists_nsmul_eq_of_eval_roots` gives
`q_*(N_{E/F}(y)) = [Γ : N] ν'`. Take `ȳ = q_*(y) - ν'`.

## `exists_isTorusProjection`

Every maximal torus `j : T → H` of a connected reductive group `H` over `F` has a projection
`p : X_*(T_K) → π₁(H)` in the sense of `IsTorusProjection`.

Proof: replace the maximal torus of the chosen presentation `chosenChoice` of `π₁(H)` by `j`,
keeping its derived cover. `Choice.exists_isConjugationComparison` conjugates `j` over `K` onto
the chosen torus. Composing the induced isomorphism of cocharacter lattices with the chosen
projection gives `p`.
