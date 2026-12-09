# The Jacquet integrals of separating sections

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationIntegral` evaluates the Jacquet
integrals `Λ_S(η, f) = kpPlaceSetWhittakerIntegral … μ ψ G̃_𝔸(S) f η`, the adelic analogue of
the local Jacquet integrals `λ_η` of §I.3 of Kazhdan and Patterson (*Metaplectic forms*, Publ.
Math. IHÉS 59 (1984), p. 74) in the place-set setting of §II.2, pp. 118–119, for the separating
sections `f`
built from `kpSeparationFactor` (`KPPlaceSetSeparationVector`). By definition
`Λ_S(η, f) = ∫ f(η σ(P_{w₀})⁻¹ ñ(Y)) ψ(-∑ᵢ Y_{i,i+1}) dY`, the integral running over the
coordinates `Y` of `N_{w₀}(𝔸_K)` (`weylInversionMatrix Fin.revPerm Y`) whose lift `ñ(Y)` lies in
`G̃_𝔸(S) = kpPlaceSetCover D S`, for the product measure of `μ`. The module proves that
`Λ_S(η', f_ν)` vanishes for `η'` off the coset `H̃_{*,𝔸}(S) η` and that `Λ_S(η, f) ≠ 0`. All
declarations are in the namespace `Langlands.KazhdanPatterson`.

The setting is that of `KPPlaceSetSeparationVector`. Below, `η = D.coverMap a` with the factors
`kpSeparationFactor D hA hH hB ω' S e wt φ` built from `e_v = a_v`, and
`σ(P_{w₀}) = D.coverMap b` with `wt v = b_v` at the places of `S` (`P_{w₀} = permGL K Fin.revPerm`,
the permutation matrix of the longest Weyl element).

## Nonvanishing of twisted integrals

- `setIntegral_ne_zero_of_re_ge` (theorem): **positivity of a twisted integral.** Let `G ≥ 0` on a
  measurable set `s`, `Re χ ≥ 1/2` wherever `G ≠ 0` on `s`, `G χ` and `G` integrable on `s`, and
  `G ≥ c > 0` on a measurable subset `t ⊆ s` of positive finite measure. Then `∫_s G χ ≠ 0`: its
  real part is at least `(1/2) ∫_s G ≥ (c/2) ν(t) > 0`.
- `setIntegral_mul_ne_zero_of_continuous` (theorem): **nonvanishing over an open set.** Let `Φ`
  and `χ` be continuous, `Φ` real and nonnegative on an open set `s`, nonzero at a point `x₀ ∈ s`,
  vanishing on `s` outside a compact set `C`, and `Re χ ≥ 1/2` wherever `Φ ≠ 0` on `s`. For a
  measure that is positive on open sets and finite on compact sets, `∫_s Φ χ ≠ 0`. The previous
  theorem applies to `G = Re Φ` with `t` the open set of the `x ∈ s` with `Re Φ(x) > Re Φ(x₀)/2`,
  which contains `x₀` and lies in `C`.

## The character on the simple root coordinates

- `norm_addChar_sum_sub_one_le` (theorem): `‖ψ(∑ tᵢ) - 1‖ ≤ ∑ ‖ψ(tᵢ) - 1‖` for an additive
  character `ψ` with values in the unit circle.
- `re_addChar_neg_simpleRootEntrySum_ge` (theorem): if `‖ψ(-X_{ij}) - 1‖ ≤ δ` for all entries and
  `r² δ ≤ 1/2`, then `Re ψ(-∑ᵢ X_{i,i+1}) ≥ 1/2` (`simpleRootEntrySum`).

## Boxes in the adeles

- `exists_finset_box_subset_of_mem_nhds_zero` (theorem): every neighbourhood of `0` in the
  restricted product `Πʳ_v [K_v, O_v]` of the completions contains a box: there are a finite set
  `T` of places and neighbourhoods `U v` of `0` such that every `x` with `x_v ∈ U v` for `v ∈ T`
  and `x_v ∈ O_v` for `v ∉ T` lies in the neighbourhood.
- `exists_finset_kpAdeleEval_box_subset` (theorem): the same for the adeles `𝔸_K`, through their
  identification with that restricted product (`kpAdeleEval`).

## Vanishing off the coset

- `mem_of_restrictedTensor_kpSeparationFactor_ne_zero` (theorem): **local separation at the
  places of `S`.** If `f(D.coverMap(a' b⁻¹ x)) ≠ 0`, with `a'_v ∈ H̃_v` for all `v` and `x_v ∈ Ñ_v`
  at the places of `S`, then `e_v⁻¹ a'_v ∈ H v` for every `v ∈ S`
  (`mem_of_kpLocalCellFactor_ne_zero`, the local factor at `a'_v w_v⁻¹ x_v` being nonzero).
- `exists_mul_eq_of_restrictedTensor_kpSeparationFactor_ne_zero` (theorem): **global separation of
  the cosets.** If moreover `a_v, a'_v ∈ L_v` and `L_v ∩ H̃_v ⊆ H v` at the places outside `S`, then
  `D.coverMap a' = h η` with `h = D.coverMap(a' a⁻¹) ∈ H̃_{*,𝔸} ∩ G̃_𝔸(S)`: at `v ∈ S`,
  `a'_v a_v⁻¹ = a_v (a_v⁻¹ a'_v) a_v⁻¹ ∈ H v` by the previous theorem and
  `IsKPLocalMaximalAbelian.conj_mem`; at `v ∉ S`, `a'_v a_v⁻¹ ∈ L_v ∩ H̃_v ⊆ H v`.
- `kpPlaceSetWhittakerIntegral_flatBorelFamily_kpSeparationFactor_eq_zero` (theorem): **the
  Jacquet integrals vanish off the coset.** If `a_v ∈ L_v` and `L_v ∩ H̃_v ⊆ H v` outside `S`, then
  for every `η' ∈ H̃_𝔸(S)` with `η' ≠ h η` for all `h ∈ H̃_{*,𝔸}(S)` and every `ν ∈ ℂʳ`,
  `Λ_S(η', f_ν) = 0` for the flat family `f_ν = flatBorelFamily … f ν`. The integrand vanishes
  identically: write `η' = D.coverMap a'` with `a'_v ∈ L_v` outside `S`, and
  `ñ(Y) = D.coverMap x` with `x` the family of the canonical local lifts
  (`borelUnipotentLift_eq_coverMap_kpRestrictedUpperUnipotentFamily`); `f_ν` is a multiple of `f`,
  and a nonzero value of `f` would put `η'` in the coset by the previous theorem.

## The nonvanishing integral

- `continuous_simpleRootEntrySum_weylInversionMatrix` (theorem): `Y ↦ ∑ᵢ Y_{i,i+1}` is
  continuous in the coordinates `Y` of `N_w(𝔸_K)`; together with the continuity of `Y ↦ ñ(Y)`
  (`continuous_borelUnipotentLift_weylInversionMatrix`, module `KPWeylInversionMatrixContinuity`)
  it gives, with the continuity of `f`, the continuity of the Jacquet integrand.
- `kpAdelicGLEval_projection_coverMap` (theorem): the component at `v` of the
  image in `GL_r(𝔸_K)` of `D.coverMap m` is `q_v(m_v)`.
- `kpRestrictedUpperUnipotentFamily_mem_liftedLevel` (theorem): if the lift of an adelic unipotent
  matrix by the canonical local lifts lies in `G̃_𝔸(S)`, its components outside `S` lie in the
  lifted levels.
- `restrictedTensor_kpSeparationFactor_coverMap_eq_prod` (theorem): **the separating vector along
  `a b⁻¹ x`.** With the places outside `S` tame, `λ_v` trivial on `L_v ∩ H v` there,
  `x_v ∈ Ñ_v` at the places of `S`, and `a_v, b_v, x_v ∈ L_v` outside `S`,
  `f(D.coverMap(a b⁻¹ x)) = ∏_{v ∈ S} φ_v(w_v⁻¹ x_v w_v)`: at `v ∈ S` by
  `kpLocalCellFactor_apply_conjugate`, and outside `S` the spherical vector is `1` on `L_v`.
- `isOpen_kpPlaceSetCover` (theorem): `G̃_𝔸(S)` is open in the adelic cover when the lifted levels
  outside `S` are open.
- `mem_kpNumberFieldIntegralRings_of_mem_adelicTameLinearLevel` (theorem): at a tame place the
  entries of the elements of the level are integral.
- `borelMatrixUpperUnipotent_weylInversionMatrix_zero` (theorem): the unipotent matrix of the zero
  coordinates is the identity.
- `kpPlaceSetWhittakerIntegral_kpSeparationFactor_ne_zero` (theorem): **the Jacquet integral of the
  separating vector does not vanish.** Assume the places outside `S` are tame with open lifted
  levels, `λ_v` is trivial on `L_v ∩ H v` there, and `a_v, b_v ∈ L_v` there; let `μ` be an
  additive Haar measure, `ψ` continuous and `f` continuous. Let the functions `φ_v` (`v ∈ S`) be real,
  nonnegative and nonzero at `1`, and let `φ_v(g) ≠ 0` force the entries above the diagonal of
  `q_v(w_v g w_v⁻¹)` into a set `Ω v`, where every adele `y` with `y_v ∈ Ω v` for `v ∈ S` and
  `y_v ∈ O_v` for `v ∉ S` lies in a compact set `C₀` and has `‖ψ(-y) - 1‖ ≤ δ`, `r² δ ≤ 1/2`.
  Then `Λ_S(η, f) ≠ 0`.

  On the open set of the `Y` with `ñ(Y) ∈ G̃_𝔸(S)` (`isOpen_kpPlaceSetCover`) the integrand is
  `Φ(Y) χ(Y)` with `Φ(Y) = ∏_{v ∈ S} φ_v(w_v⁻¹ ñ_v(Y) w_v)` (the previous product formula) and
  `χ(Y) = ψ(-∑ᵢ Y_{i,i+1})`. The function `Φ` is continuous (since `f` is), real and nonnegative,
  and nonzero at `Y = 0`. Where `Φ(Y) ≠ 0`, the entries of `ñ_v(Y)`, that is the components of the
  coordinates `Y_p`, lie in `Ω v` at the places of `S` and are integral outside `S`, so every
  `Y_p ∈ C₀` and `‖ψ(-Y_p) - 1‖ ≤ δ`; hence `Φ` vanishes outside the compact set `C₀^ι` and
  `Re χ ≥ 1/2` there (`re_addChar_neg_simpleRootEntrySum_ge`).
  `setIntegral_mul_ne_zero_of_continuous` applies to the product of Haar measures.
