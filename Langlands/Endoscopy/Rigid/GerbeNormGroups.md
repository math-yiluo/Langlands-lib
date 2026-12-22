# Norm groups for the finite levels of `u`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), 559–632 (source id `kaletha-rigid-inner-forms-2016`), proof of Theorem 3.1
(`H¹(Γ, u) = 0`). This file supplies the step of that proof that uses local class field theory:
for every level `i = (N, n)` there is a level `j = (N', n) ≥ i` such that `N_{E'/E}(E'^×)` lies
in `E^{×n}`, where `E = K^N` and `E' = K^{N'}`. It is stated in terms of `Γ`-invariant maps
`Γ/N → Kˣ` (the form used by `exists_le_transitionU_eq_coboundary` in
`Langlands.Endoscopy.Rigid.LevelVanishing`), and the identification of the transition map on
invariant maps with the field norm is proved here.

Notation, from `Langlands.Endoscopy.Rigid.Gerbe` and `Langlands.Endoscopy.Rigid.LevelTransition`:
`Γ = K ≃ₐ[F] K`; for a level `i`, `i.subgroup` is its open normal subgroup `N`, `i.order` its
order `n`, `LevelMaps i` the group of maps `Γ/N → Kˣ` with the action
`(σ • f)(x) = σ(f(σ⁻¹ x))`, and `transitionMaps h` (for `h : i ≤ j`) sends `f` to
`a ↦ ∏_{b ↦ a} f(b)^{n_j / n_i}`, the product over the fibre `fibre h a` of `Γ/N_j → Γ/N_i`.
`levelInv i e` is the map `τN ↦ τ(e)`.

## Invariant maps

- `LevelMaps.exists_smul_eq_and_eq_pow`: if `t` is a `Γ`-invariant map in `LevelMaps i` and
  `t(1) = c^m` with `c ∈ Kˣ` fixed by `N`, then `t = g^m` for a `Γ`-invariant `g`, namely
  `g = levelInv i c` (an invariant map is determined by its value at the trivial coset,
  `apply_mk_eq_of_smul_eq`).

## The transition map is the norm

Assume `IsGalois F K`, and let `h : i ≤ j`.

- `out_mem_of_mem_fibre`: the chosen representatives of the cosets in the fibre of
  `Γ/N_j → Γ/N_i` over the trivial coset lie in `N_i`.
- `algebraMap_norm_eq_prod_fibre`: let `E₀ ≤ M` be intermediate fields with
  `Gal(K/E₀) = N_i`, `Gal(K/M) = N_j` and `M/F` finite. For `x ∈ M` (as an element of
  `extendScalars hE`, i.e. of `M` viewed over `E₀`), the norm `N_{M/E₀}(x)`, mapped to `K`, is
  the product of `b(x)` over the representatives `b` of the fibre above the trivial coset.
  Proof: the representatives, seen in `Gal(K/E₀)` through `fixingSubgroupEquiv`, restrict to a
  bijection from the fibre (which is `N_i/N_j`) onto the `E₀`-embeddings `M → K`. Injectivity:
  two representatives with the same restriction to `M` differ by an element of
  `Gal(K/M) = N_j`. Surjectivity: an embedding extends to an element of `Gal(K/E₀)`
  (`AlgHom.liftNormal`), whose coset lies in the fibre. The norm is then the product over the
  embeddings (`Langlands.ClassFieldTheory.Global.algebraMap_norm_eq_prod_of_bijective`).
- `exists_le_transitionMaps_eq_pow_of_norm`: let `E₀ ≤ M` with `Gal(K/E₀) = N_i` and `M/F`
  finite Galois, and suppose every nonzero `x ∈ M` has `N_{M/E₀}(x) = c^n` for some `c ∈ E₀`
  (`n` the order of `i`). Then there are a level `j` of order `n` and `h : i ≤ j` such that
  `transitionMaps h` sends every `Γ`-invariant map in `LevelMaps j` to the `n`-th power of a
  `Γ`-invariant map in `LevelMaps i`. Proof: take `j = (Gal(K/M), n)`, which lies above `i`
  since `E₀ ≤ M`. For invariant `f`, the value `f(1)` is fixed by
  `N_j` (`apply_one_fixed_of_smul_eq`), so it lies in `M`. The transition map has exponent
  `n/n = 1`, and its value at the trivial coset is `∏_b f(b) = ∏_b b(f(1)) = N_{M/E₀}(f(1)) = c^n`
  by `algebraMap_norm_eq_prod_fibre`. The transition of an invariant map is invariant
  (`transitionMaps_smul`), and `c` is fixed by `N_i`; `LevelMaps.exists_smul_eq_and_eq_pow`
  concludes.

## The two cases of a local field

- `exists_le_transitionMaps_eq_pow_of_fieldNormSubgroup` (assuming `IsGalois F K`): let `E₀` be
  finite over `F` with `Gal(K/E₀) = N_i`, and let `F'` be an intermediate field of `K/E₀`,
  finite over `E₀`, whose norm group `fieldNormSubgroup E₀ F'` is the subgroup of `n`-th powers
  in `E₀ˣ`. Then the conclusion of `exists_le_transitionMaps_eq_pow_of_norm` holds. Proof: `F'`
  is finite over `F`, so its normal closure `M` over `F` in `K` is finite Galois over `F` and
  contains `E₀` and `F'`. For nonzero `x ∈ M`, the norm `y = N_{M/F'}(x)` is nonzero, so
  `N_{F'/E₀}(y)` is an `n`-th power by the hypothesis, and it equals `N_{M/E₀}(x)` by
  transitivity of norms (`Algebra.norm_norm`, after identifying `F'` with the corresponding
  intermediate field of `M/E₀` by `restrictAlgEquiv`).
- `exists_le_transitionMaps_eq_pow_of_nonarchimedean`: for `F` a nonarchimedean local field of
  characteristic `0` (`IsNonarchimedeanLocalField`, `CharZero F`) and `K` a separable closure,
  the conclusion holds for every level `i`. Proof: `E₀ = K^{N_i}` is finite over `F` and
  `Gal(K/E₀) = N_i`; the existence theorem
  `Langlands.GaloisCohomology.Local.exists_fieldNormSubgroup_eq_of_range_pow_le` gives a finite
  (abelian) extension `F'` of `E₀` in `K` whose norm group is the group of `n`-th powers, and the
  previous statement applies.
- `finiteDimensional_of_archimedean`: if `K` is a separable closure of `F` and `F` is
  isomorphic to `ℝ` or to `ℂ`, then `K` is finite over `F`. For `F ≅ ℝ`, `K` embeds over `F` into
  the algebraic closure of `F`, which has degree `2`
  (`Langlands.FieldTheory.finrank_algebraicClosure_of_equiv_real`). For `F ≅ ℂ`, `K` embeds over
  `F` into `ℂ`, which is finite over `F` through the isomorphism.
- `exists_norm_eq_pow_of_isSepClosed`: if `K` is separably closed and `n ≠ 0` in `K`, then for
  every intermediate field `E₀` and every `x` in `K` viewed over `E₀` (`extendScalars` of
  `E₀ ≤ ⊤`), `N_{K/E₀}(x)` is an `n`-th power in `E₀`: `x = y^n` and `N(x) = N(y)^n`.
- `exists_le_transitionMaps_eq_pow_of_finiteDimensional`: if `K` is a separable closure of `F`,
  of characteristic `0` and finite over `F`, the conclusion holds for every level `i`, with
  `M = K` in `exists_le_transitionMaps_eq_pow_of_norm` and the previous statement.

## Main statement

`exists_le_transitionMaps_eq_pow`: let `K` be a separable closure of `F` and `inv` a local
invariant (`IsLocalInvariant F K inv`, `Langlands.Endoscopy.Rigid.Gerbe`). For every level `i`
there are a level `j` and `h : i ≤ j` with `j.order = i.order` such that every `Γ`-invariant
`f ∈ LevelMaps j` satisfies `transitionMaps h f = g ^ n` for a `Γ`-invariant `g ∈ LevelMaps i`,
`n = i.order`. Proof: in the nonarchimedean case of `IsLocalInvariant`, `F` is a
nonarchimedean local field of characteristic `0`; in the archimedean case `F` is isomorphic to
`ℝ` or `ℂ`, hence of characteristic `0`, and `K/F` is finite.
