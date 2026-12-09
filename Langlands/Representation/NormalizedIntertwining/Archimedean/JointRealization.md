# Joint Levi realizations over finitely many archimedean places

This module extends the one-place realizations of `LeviRealization` to a finite family of archimedean places at once, with an additional coefficient space for the remaining places. The data are a finite index type `ι` of places, a field `𝕜 i` (`ℝ` or `ℂ`) at each place, one block shape `B` of size `N`, blocks `π i : Blocks (𝕜 i) B`, parameters `s i : Fin B.length → ℂ` and a complex vector space `W`.

## Definitions

- `JointCoefficients W π` is the algebraic tensor product `W ⊗ (⨂_i LeviCoefficients (π i))`. `JointLevi 𝕜 B` is the type `∀ i, B.Levi (𝕜 i)` of families of block Levi elements, one at each place.
- `slotRealization Θ i c w m` is the map of one place obtained from a linear map `Θ : JointCoefficients W π → (JointLevi 𝕜 B → ℂ)`. It fixes the vector `c ∈ W`, the coefficient vectors `w j` and the Levi arguments `m j` at the places `j ≠ i`. Its value at `v` is the function `a ↦ Θ(c ⊗ ⨂_j w'_j)(m')`, where `w'` and `m'` are `w` and `m` with entry `i` replaced by `v` and `a` (`slotRealization_apply`). The entries of `w` and `m` at `i` are not used (`slotRealization_congr`).
- `IsJointRealization Θ` requires every such slot map to satisfy `IsLeviRealization`: smoothness on the block Levi, equivariance for the compact Levi action, and the derivative law, at each place separately.
- `jointTransport s Θ` (the transport `T_Θ`) is the linear map from `W ⊗ (⨂_i inducedKFinite (π i) (s i))` to functions on `∀ i, GL_N(𝕜 i)`. At a family `g` it uses the chosen parabolic–unitary factorizations `g_i = p_i k_i` of `Stages.iwasawaParabolic` and `Stages.iwasawaCompact`. On a tensor `c ⊗ ⨂_i f_i` its value is

  `∏_i χ_{s_i}(m(p_i)) · Θ(c ⊗ ⨂_i leviTensorSlice (s i) k_i f_i)((m(p_i))_i)`,

  where `χ_{s_i}` is `inducingCharacter B (s i)` and `m(p_i)` is the Levi projection of `p_i`. `jointValue s Θ p k` is this expression for arbitrary factorizations, and `jointSlice s k` is the tensor product of the slice maps `leviTensorSlice`.
- `jointPermuted σ Θ` (the permuted realization `Θ^σ`) applies `permutedRealization σ` at every place. It reindexes each factor `LeviCoefficients (π i)` and each Levi argument by the block permutation `σ` and leaves `W` unchanged (`jointPermuted_apply`).

## Results

- `jointValue_eq_transport`: for a joint realization and each place `i`, `jointValue` is the product of the inducing characters at the places `j ≠ i` with the one-place `transportRealization (s i)` of the slot map at `i`, evaluated at `p_i k_i`. The proof evaluates `transportRealization_parabolic` for the slot map.
- `jointValue_update` and `jointValue_congr`: the value depends on the factorizations only through the products `p_i k_i`. Changing the factorization at one place leaves the value unchanged by the previous item, because the one-place transport depends only on `p_i k_i`. Induction over the finite set of places where the factorization has already been changed gives the general case.
- `jointTransport_parabolic` and `jointTransport_tmul_tprod_parabolic`: the joint transport can be evaluated in any parabolic–unitary factorization of the components.
- `jointTransport_update`: with the sections and the points at the other places fixed, the joint transport as a function of the point `x` at place `i` is `transportRealization (s i)` of the slot map at `i`. The slot map uses the slices and Levi projections of the chosen factorizations at the other places. The result is multiplied by the inducing characters of those places. The multi-place transport of an intertwining integral iterates over the places using this identity.
- `slotRealization_jointPermuted` and `IsJointRealization.permuted`: the slot maps of `Θ^σ` are the permuted slot maps of `Θ`, so `Θ^σ` is a joint realization by `IsLeviRealization.permuted`.
- `linearMap_ext_tmul_tprod`: linear maps out of `W ⊗ (⨂_i M_i)` are determined by their values on the tensors `c ⊗ ⨂_i f_i`.

## Mathematical origin

The joint realization is a derived construction: it is the tensor extension over finitely many archimedean places of the one-place realization and transport of `LeviRealization`, with an additional coefficient factor `W` that the realization laws leave untouched. The sources that motivate it are in C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989). In §I.1, pp. 606–607, they fix the conventions of normalized parabolic induction used by `LeviRealization`. In §II.1, pp. 643–644, they describe induced sections in the compact picture, as functions with values in the space of cusp forms on the Levi, and normalize the intertwining operators globally by products of local factors. At the opening of §III.1, pp. 649–650, before Lemma III.1, they write the normalized global operator on sections that are spherical outside a finite set of places as a finite product of normalized local operators. In the Appendix, p. 668, a globally induced section is evaluated as a scalar function at the identity of the Levi. On p. 671 (after Lemma 1) the globally induced representation is identified with a restricted tensor product of local induced representations; writing a section as a finite sum of tensors over the places is an algebraic consequence of that identification. A joint realization models such a scalar evaluation jointly in the archimedean Levi variables. Fixing all places but one recovers the one-place realization, and the joint transport is the induced function on the product of the archimedean groups. [Original article](https://doi.org/10.24033/asens.1595)
