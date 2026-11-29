# The Euclidean model of `𝔞_0` for the main terms of Lapid's §8

Module `Langlands.Global.LocalWavePacketMainTermEuclideanModel`, namespace
`Langlands.Global.MainTermEuclidean`. Lapid (2011, §8, p.328) regroups the main terms of the
inner product of two wave packets into `(G, M)`-families and applies his Lemma 8, which lives in a
Euclidean space with a root system. The module
`Langlands.Global.LocalWavePacketMainTermChamberStatement` formulates the chamber combinatorics in
the Euclidean model of `Langlands.LinearAlgebra.GMFamilies`: a Euclidean space `E` with a linear
isomorphism `eV : 𝔞_0 = V T ≃ E`, the Riesz vectors `rootVectorIn eV α` of characters, and the
chamber spaces `standardChamberSpace eV S = eV(𝔞_S)`. This module relates this model to the spaces
of the group: `𝔞_0^* = Vstar T`, the parameter spaces `𝔞_S^*` of the standard parabolic subgroups
and their restriction maps `restrictToTorus` to `𝔞_0^*`.

## Results

General linear algebra:

- `exists_linearEquiv_euclidean`: a symmetric positive definite bilinear form `C` on a
  finite-dimensional real space `V` is `C(x, y) = ⟪eV x, eV y⟫` for a linear isomorphism
  `eV : V ≃ ℝⁿ` onto Euclidean space. Proof: take a `C`-orthogonal basis
  (`LinearMap.BilinForm.exists_orthogonal_basis`) and rescale its vectors by `C(v_i, v_i)^{-1/2}`.

For a split maximal torus `T` of `G` (the data `i`, `ν` of the standard parabolic subgroups):

- `exists_weylInvariant_euclidean`: if the relative Weyl group is finite, there is such an
  `eV : 𝔞_0 ≃ ℝʳ` in which the relative Weyl group acts by isometries. Proof: apply
  `exists_linearEquiv_euclidean` to the Weyl-invariant positive form of
  `exists_relativeWeyl_realInnerProducts`.
- `inner_rootVectorIn`: `⟪rootVectorIn eV χ, h⟫ = ⟨χ, eV⁻¹ h⟩`.
- `mem_standardChamberSpace`, `standardChamberSpace_eq_orthogonal`,
  `orthogonal_standardChamberSpace`: `eV(𝔞_S)` is the set of `h` with `⟨α, eV⁻¹ h⟩ = 0` for
  `α ∈ S`, it is the orthogonal complement of the span of the Riesz vectors of `S`, and its
  orthogonal complement is that span.
- `mem_centralSpace_iff`: if `R` is the set of Riesz vectors of the relative roots, then
  `centralSpace R` is the image under `eV` of `relativeCentralDirections i`, the common kernel of
  the relative roots (that is, `eV(𝔞_G)`).
- `pair_restrictToTorus_of_weyl`: if a linear map `σ : 𝔞_J^* → 𝔞_S^*` is realized on restrictions
  by a Weyl element `w`, i.e. `(σ y)|_T = w · y|_T`, then `σ` preserves the pairing with every
  `w`-fixed vector of `𝔞_0`, in particular with `𝔞_G`.
- `pair_restrictToTorus_corootVector`: if the restrictions from `𝔞_S^*` land in the annihilator of
  the coroots of `S`, they vanish on the coroot `β^∨` of every `β ∈ S`.
- `symm_rootVectorIn`: if `eV(α^∨) = (2/‖α‖²) α` for the relative roots (Riesz vectors written
  `α`), then `eV⁻¹ α = (‖α‖²/2) α^∨`.
- `pair_restrictToTorus_restrictedRoot`: for `m ∈ 𝔞_S^*` and `h' ∈ E`,
  `⟨m|_T, eV⁻¹ h'⟩ = ⟨m|_T, eV⁻¹ pr_{𝔞_S} h'⟩`. Proof: `h' − pr_{𝔞_S} h'` lies in the span of the
  Riesz vectors of `S`, and these are multiples of `eV` of the coroots of `S`, on which `m|_T`
  vanishes.
- `pair_corootVector_of_simpleRootTranspose`: if `v ∈ eV(𝔞_J)` is the transpose image under `σ`
  of the projection of the root `α` to `eV(𝔞_S)` (`IsSimpleRootTranspose`), then
  `⟨(σ y)|_T, α^∨⟩ = (2/‖α‖²) ⟨y|_T, eV⁻¹ v⟩`. This expresses the denominators of the main term
  through the simple roots of the chamber of `σ` in the Euclidean model.
- `chamberParamLinear`, `chamberParamLinear_apply`: the linear map `𝔞_J^* → (eV 𝔞_J)^*`,
  `μ ↦ (h ↦ ⟨μ|_T, eV⁻¹ h⟩)`.
- `bijective_chamberParamLinear`: if restriction `𝔞_J^* → 𝔞_0^*` is injective with image the
  annihilator of the coroots of `J`, and this annihilator is in perfect pairing with
  `rootAnnihilator T J` (`𝔞_J`), then `chamberParamLinear` is bijective. Proof: injectivity and
  surjectivity of the left map of the perfect pairing, transported along `eV`. The hypotheses
  hold for standard parabolic subgroups by `parabolicSpacesComparison` and
  `standardLeviRealDecomposition`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in *On
Certain L-Functions*, Clay Math. Proc. 13 (2011), §8, p.328, following J. Arthur, *On a family of
distributions obtained from Eisenstein series II: Explicit formulas*, Amer. J. Math. 104 (1982),
§1, pp.1292–1296, where the spaces `𝔞_S`, the Weyl sets `W(𝔞_M, 𝔞_{M₁})` and the roots of the
chambers are described in a Euclidean space with a Weyl-invariant inner product.
