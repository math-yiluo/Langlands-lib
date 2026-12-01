# Nakayama's lemma for the congruence–Lie homomorphism

Lean module: `Langlands.GroupScheme.IntegralModel.CongruenceLieNakayama`.

Let `R` be a local domain with fraction field `K`, `G` an affine group over `K` and `M` an
integral model of `G` over `R`, with Lie lattice `Lie(M)` in the generic Lie algebra
`GenericLie R G` and `M.lieLatticeAt n = 𝔪ⁿ Lie(M)`. For a smooth model and levels
`n ≤ m ≤ 2n`, `M.congruenceLieHom` is the homomorphism from the `n`-th congruence subgroup
`M(R)_n` to `𝔪ⁿ Lie(M) / 𝔪ᵐ Lie(M)` (`M.congruenceLieQuotient n m`) of Kaletha–Prasad
Proposition A.5.19(3).

## Definitions and results

- `congruenceLieImage M V n m`: for an `R`-submodule `V` of `GenericLie R G`, the image of
  `𝔪ⁿ V ∩ 𝔪ⁿ Lie(M)` in `𝔪ⁿ Lie(M) / 𝔪ᵐ Lie(M)`.
- `Hom.congruenceLieQuotientMap_mem`: if `φ : N.Hom M f` is a homomorphism of models over a group
  homomorphism `f : H → G` and the differential of `f` carries `Lie(N)` into `V`, then the induced
  map `N.congruenceLieQuotient n m → M.congruenceLieQuotient n m` takes values in
  `M.congruenceLieImage V n m`. For `Y ∈ 𝔪ⁿ Lie(N)`, its image `df(Y)` lies in
  `𝔪ⁿ df(Lie(N)) ⊆ 𝔪ⁿ V` and, by `Hom.map_lieLattice_le`, in `𝔪ⁿ Lie(M)`.
- `lieLattice_le_of_congruenceLieHom_mem`: let `R` be a Henselian discrete valuation ring, `M` a
  smooth model, `V` a submodule and `n < m ≤ 2n`. If `M.congruenceLieHom` takes all its values in
  `M.congruenceLieImage V n m`, then `Lie(M) ⊆ V`.

## Proof of the last result

Let `ϖ` be a uniformizer, so `𝔪ᵏ N = ϖᵏ N` for every submodule `N`.

1. The congruence–Lie homomorphism is surjective over a Henselian base
   (`congruenceLieHom_surjective`). Every element of `𝔪ⁿ Lie(M)` therefore agrees modulo
   `𝔪ᵐ Lie(M)` with an element of `𝔪ⁿ V`: `𝔪ⁿ Lie(M) ⊆ 𝔪ⁿ V + 𝔪ᵐ Lie(M)`.
2. For `X ∈ Lie(M)` write `ϖⁿ X = ϖⁿ Y + B` with `Y ∈ V` and `B ∈ 𝔪ᵐ Lie(M) ⊆ 𝔪ⁿ⁺¹ Lie(M)`, so
   `B = ϖⁿ⁺¹ Z` with `Z ∈ Lie(M)`. Multiplication by `ϖⁿ` is injective on the generic Lie
   algebra (a `K`-vector space, `GenericLie.smul_def`), so `X = Y + ϖ Z`. Hence
   `Lie(M) ⊆ V + 𝔪 Lie(M)`.
3. `Lie(M)` is finitely generated (`lieLattice_isLattice`), so Nakayama's lemma
   (`Submodule.le_of_le_smul_of_le_jacobson_bot`) gives `Lie(M) ⊆ V`.

## Source

The congruence–Lie homomorphism and its surjectivity over a Henselian base are Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), `kaletha-prasad-2023-bruhat-tits-new-approach`,
Proposition A.5.19(3) (pp. 642–643). The Nakayama argument above is derived from it to compare a
Lie lattice with a submodule given by generators of the congruence subgroups; it is the step of
the proof of KP §13.3.3 (pp. 470–471) in `KPMoyPrasadLieSpanProof`.
