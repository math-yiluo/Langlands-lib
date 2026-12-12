# Cartan elements conjugate into a compact set

Module `Langlands.Representation.RealReductive.CartanConjugateCompact`.

## Main result

`RealReductiveGroup.exists_isCompact_cartanSubgroup_of_conj_mem`: let `R` be of inner type
(`R.IsInnerType`), `𝔥` a θ-stable Cartan subalgebra with Cartan subgroup `H ⊆ ⁰G`, and
`C ⊆ G` compact. Then there is a compact `K ⊆ H` containing every `h ∈ H` for which
`y⁻¹ h y ∈ C` for some `y ∈ G`.

This is the step behind the compact support of the invariant integral of a compactly supported
function (Wallach 1988, 7.4.6 and 7.4.10, printed pp. 247 and 250; Harish-Chandra's
compactness lemma for semisimple orbits meeting a compact set). The Lean proof bounds root
characters by eigenvalues and does not use the Cartan decomposition of `G` beyond the polar
decomposition of `H`.

## Proof

1. `norm_le_sum_norm_of_mulVec_eq_smul`: an eigenvalue `l` of a complex square matrix `M`
   satisfies `|l| ≤ Σ_{i,j} |M_{ij}|` (take the coordinate of largest modulus of an
   eigenvector).
2. `exists_bound_eigenvalue_complexAdjoint`: the matrix entries of `Ad(g)` on `𝔤_ℂ` in a fixed
   basis are continuous in `g` (`continuous_apply_complexAdjoint`), so on a compact `C ⊆ G`
   every eigenvalue of `Ad(g)` is bounded by one constant.
3. `exists_bound_cartanRootCharacter_of_conj_mem`: for a root `α` and `0 ≠ Z ∈ 𝔤_α`,
   `Ad(h) Z = ξ_α(h) Z` (`complexAdjoint_eq_cartanRootCharacter_smul`), so `Ad(y⁻¹ h y)` has
   the eigenvector `Ad(y⁻¹) Z` with eigenvalue `ξ_α(h)`. Hence `|ξ_α(h)|` is bounded when
   `y⁻¹ h y ∈ C`.
4. `norm_eq_one_of_compactSpace`: a continuous character of a compact group into `ℂˣ` has
   values of modulus one (bounded powers).
5. `mem_center_of_forall_cartanRoot_eq_zero`: an `X ∈ 𝔥` on which every root vanishes is
   central in `𝔤`. Indeed `ad(1 ⊗ X)` vanishes on `𝔥_ℂ` and on every root space, and these
   span `𝔤_ℂ` (`top_le_range_sup_iSup_cartanRootSpace`).
6. Main result. Apply step 3 to `C` and to `C⁻¹` (for `h⁻¹`): `|ξ_α(h)|` and `|ξ_α(h)|⁻¹` are
   at most a constant `B` for every root. Write `h = t · exp X` with `t` in the compact part
   `T` of `H` (`cartanCompactPart`, the intersection with the maximal compact subgroup) and `X ∈ 𝔥 ∩ 𝔭 ∩ ⁰𝔤` (`exists_cartanSubgroupPolar`). By step 4 applied to `T`,
   `|ξ_α(t)| = 1`, and `ξ_α(exp X) = e^{α(X)}` (`cartanRootCharacter_eq_exp_of_coe_eq_exp`), so
   `|Re α(X)| ≤ log B`. The linear map `X ↦ (Re α(X))_α` on `𝔥 ∩ 𝔭 ∩ ⁰𝔤`, indexed by the
   finite set of roots (`finite_cartanRoots`), is injective: if all `Re α(X)` vanish then all
   `α(X)` vanish (roots are real on `𝔥 ∩ 𝔭`, `cartanRoot_im_eq_zero_of_mem_pSpace`), so `X` is
   central by step 5, hence in `𝔞_G ∩ ⁰𝔤 = 0`
   (`eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup`). An injective linear map from a
   finite-dimensional space is a closed embedding, so the `X` with all `|Re α(X)| ≤ log B` form
   a compact set, and `K` is its image with `T` under the polar homeomorphism.
