# Proof of KP Proposition 13.7.4 (1) for points of the apartment

`Langlands.Geometry.Building.degenerateCosetOfDeeperIntersection` proves the
Library proposition
`Langlands.Geometry.Building.DegenerateCosetOfDeeperIntersectionStatement`
(module `Langlands.Geometry.Building.KPDegenerateCosetStatement`) at
arbitrary universe `u`. The theorem's type is exactly that proposition.

## The statement proved

`F` is a nonarchimedean local field and `P : ParahoricBuildingData G`
supplied building data for `G` over `F`, with maximal split torus
`P.i : S → G`. `L : P.LieFiltrationData` supplies the lattices `z_t` and
`u_ψ`, and `𝔤_{x,r}`, `𝔤_{x,r+}` are `L.lieFiltrationReal x r` and
`L.lieFiltrationPlusReal x r`. For points `x, y` of the apartment, real
`r < s` and `X ∈ 𝔤_{x,r}`: if some `Y ∈ 𝔤_{y,s}` has `Y − X ∈ 𝔤_{x,r+}`,
then `X + 𝔤_{x,r+}` contains an element contracted by a 1-parameter
subgroup of `G` over `F` (`IsDegenerateLieCoset`, KP Definition 13.6.5).

The proof assumes nothing more on `L`, on `P` or on the sign of `s`. For
periodic `L`, `𝔤_{x,r+} ⊆ 𝔤_{x,r}` (`lieFiltrationPlusReal_le`), so the
translate is KP's coset in `𝔤_{x,r}/𝔤_{x,r+}`. The proof does not use this.

## Declarations

- `cocharacterPositiveLie_eq_iSup_succ`: `𝔤_{>0}(ν)` is the sum of the
  weight spaces of `ν` for the characters `t ↦ tⁿ⁺¹` of `𝔾_m`.
- `integralLieSubspace W`: the `𝒪[F]`-submodule of `GenericLie 𝒪[F] G`
  underlying an `F`-subspace `W` of `Lie(G)`.
- `ParahoricBuildingData.positivePairingLie P λ` and
  `ParahoricBuildingData.nonpositivePairingLie P λ`: for a cocharacter `λ`
  of `S`, the sums `𝔤⁺(λ)` and `𝔤⁻(λ)` of the weight spaces of `S` of the
  characters `χ` with `⟨χ, λ⟩ > 0`, respectively `⟨χ, λ⟩ ≤ 0`.
- `weightSpace_le_positivePairingLie`,
  `weightSpace_le_nonpositivePairingLie`: a weight space lies in the sum of
  its sign.
- `disjoint_nonpositivePairingLie`,
  `iSup_weightSpace_le_nonpositivePairingLie_sup`,
  `isCompl_nonpositivePairingLie`: `Lie(G) = 𝔤⁻(λ) ⊕ 𝔤⁺(λ)`.
- `cocharacterPositiveLie_eq_positivePairingLie`: `𝔤_{>0}(λ) = 𝔤⁺(λ)` for
  the 1-parameter subgroup `𝔾_m → S → G` of `λ`.
- `rootLieSpace_le_positivePairingLie`,
  `rootLieSpace_le_nonpositivePairingLie`: `Lie(U_a)` lies in `𝔤⁺(λ)` if
  `⟨a, λ⟩ > 0` and in `𝔤⁻(λ)` if `⟨a, λ⟩ ≤ 0`.
- `LieFiltrationData.centralizerLieImage_le_nonpositivePairingLie`: the
  image of `z_t` lies in `𝔤⁻(λ)`.
- `LieFiltrationData.lieFiltration_le_inf_sup`: the splitting at depth
  `t ≥ 0`.
- `LieFiltrationData.exists_sub_mem_cocharacterPositiveLie`: KP Lemma
  13.7.3 for `x, y` in the apartment and real `s`.
- `degenerateCosetOfDeeperIntersection`: the target.

## The proof

1. **A cocharacter with the signs of `y − x`.** Lift `y −ᵥ x` from
   `TranslationSpace P.i` to `w ∈ V(S) = ℝ ⊗ X_*(S)`. There are finitely
   many relative roots (`IsSplitTorus.finite_relativeRoots`), so
   `exists_cocharacter_sign_eq` gives an integral cocharacter `λ` of `S`
   with `⟨a, λ⟩ > 0 ⇔ a(w) > 0` for every relative root `a`. For an affine
   root `ψ` with derivative `rootForm P.i a`,
   `ψ(y) − ψ(x) = ψ.linear (y −ᵥ x) = a(w)`
   (`AffineMap.linear_apply_vsub`, `rootForm_mk`). Hence `⟨a, λ⟩ ≤ 0`
   implies `ψ(y) ≤ ψ(x)`.
2. **Weight splitting.** `S` is split, so `Lie(G)` is the internal direct
   sum of the weight spaces of `S`
   (`isInternal_weightSpace_of_isSplitTorus`). Every character has
   `⟨χ, λ⟩ > 0` or `⟨χ, λ⟩ ≤ 0`, so `𝔤⁻(λ)` and `𝔤⁺(λ)` are complementary
   (`isCompl_nonpositivePairingLie`). By the published
   `iSup_nat_succ_weightSpace_cocharacter`,
   `𝔤_{>0}(λ) = 𝔤⁺(λ)` for `𝔾_m → S → G`.
3. **Each generator of `𝔤_{y,t}` has a sign.** `𝔤_{y,t}`, `t ≥ 0`, is
   spanned by the image of `z_t` and the `u_ψ` with `ψ(y) ≥ t`
   (`lieFiltration`). The image of `z_t` lies in the weight-zero space
   (`Lie.mem_weightSpace_zero_of_mem_torusCentralizer`, since
   `P.centralizer` represents the torus centralizer), so in `𝔤⁻(λ)` and in
   `𝔤_{x,t}`. Let `ψ` have derivative `rootForm P.i a`. By the field
   `affineRootLie_le` of `L`, `u_ψ ⊆ Lie(U_a)`, the sum of the weight spaces
   of the `n a`, `n ≥ 1`. Since `⟨n a, λ⟩ = n ⟨a, λ⟩`: if `⟨a, λ⟩ > 0`, then
   `u_ψ ⊆ 𝔤⁺(λ)`. If `⟨a, λ⟩ ≤ 0`, then `u_ψ ⊆ 𝔤⁻(λ)` and, by step 1,
   `ψ(x) ≥ ψ(y) ≥ t`, so `u_ψ ⊆ 𝔤_{x,t}`. Hence
   `𝔤_{y,t} ⊆ (𝔤_{x,t} ∩ 𝔤⁻(λ)) + 𝔤⁺(λ)` (`lieFiltration_le_inf_sup`).
4. **All real depths at once.** Let `p` be the projection of `Lie(G)` onto
   `𝔤⁻(λ)` along `𝔤⁺(λ)` (`Submodule.projection`), `A = p(Y)` and
   `B = Y − A ∈ 𝔤⁺(λ)` (`Submodule.sub_projection_mem`). Let
   `n = ⌈−s⌉₊` and `t = s + n ≥ 0`. By definition of `lieFiltrationReal`,
   every `a • Y` with `a ∈ 𝔪ⁿ` lies in `𝔤_{y,t}`, so step 3 writes it as
   `A' + B'` with `A' ∈ 𝔤_{x,t} ∩ 𝔤⁻(λ)` and `B' ∈ 𝔤⁺(λ)`. The map `p` is
   `F`-linear and `a` acts through `𝒪[F] → F` (`GenericLie.smul_def`), so
   `a • A = p(a • Y) = A' ∈ 𝔤_{x,t}`. Hence `A ∈ 𝔤_{x,s}`
   (`exists_sub_mem_cocharacterPositiveLie`). No uniformizer and no case
   distinction on the sign of `s` is needed.
5. **Conclusion.** `B ∈ 𝔤⁺(λ) = 𝔤_{>0}(λ)`, so `B` is nilpotent for the
   1-parameter subgroup `𝔾_m → S → G` of `λ`. Since `s > r`,
   `𝔤_{x,s} ⊆ 𝔤_{x,r+}` (`lieFiltrationReal_le_lieFiltrationPlusReal`).
   So `B − X = (Y − X) − A ∈ 𝔤_{x,r+}`, and `X + 𝔤_{x,r+}` contains the
   nilpotent element `B`.

The hypothesis `X ∈ 𝔤_{x,r}` is not used. No periodicity of `L` and no
apartment axiom is used. The theorem uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Relation to the source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`; printed page numbers are the
PDF page numbers minus 31.

- Lemma 13.7.3, printed p. 483, PDF p. 514: `𝔤_{y,r} ⊂ 𝔤_{x,r} + N` for
  `x, y ∈ B(G)`. Its proof assumes `x, y ∈ A`, writes `x = v + y`, and
  splits `𝔤 = 𝔫 ⊕ 𝔷 ⊕ 𝔫⁻` along the roots with `a(v) > 0`, `a(v) = 0` and
  `a(v) < 0`. Then `(𝔫 ∩ 𝔤_{y,r}) ⊕ (𝔷 ∩ 𝔤_{y,r}) ⊂ 𝔤_{x,r}`, and `𝔫⁻` is
  the Lie algebra of the unipotent radical of a parabolic subgroup, so
  `𝔫⁻ ⊂ N`. Here `v = x − y`, so `𝔫⁻` is spanned by the root spaces with
  `a(y − x) > 0`, which lie in `𝔤⁺(λ)`. The Lean proof does not use
  parabolic subgroups: it exhibits the cocharacter `λ` that contracts
  `𝔤⁺(λ)` (step 1). It merges `𝔫` and `𝔷` into `𝔤⁻(λ)` and takes a
  projection instead of KP's decomposition of `𝔤_{y,r}`.
- Proposition 13.7.4 (1), same page: by Lemma 13.7.3,
  `𝔤_{y,s} ⊂ 𝔤_{x,s} + N ⊂ 𝔤_{x,r+} + N`, so a coset `Ξ` of
  `𝔤_{x,r}/𝔤_{x,r+}` meeting `𝔤_{y,s}` contains a nilpotent element. This
  is step 5.
- The authors' corrections of 1 November 2024
  (`kaletha-prasad-2024-corrections`) contain no entry on Lemma 13.7.3 or
  Proposition 13.7.4.
