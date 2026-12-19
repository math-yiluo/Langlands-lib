# Tame Galois action in residue and uniformizer coordinates: proof

Module `Langlands.Endoscopy.Weighted.TameOperatorProof`.

It proves `Langlands.Endoscopy.Weighted.TameOperatorStatement` as the theorem
`Langlands.Endoscopy.Weighted.tameOperatorStatement`: for every tame frame `B`
over a frame `A : FieldFrame k F` of a nonarchimedean local field `F`, the tame
field `B.tameField` is normal over `F`; every pair of tame coordinates
`τ : TameOperator k` is realized by exactly one automorphism of `B.tameField`
over `F`; and every such automorphism realizes exactly one pair of coordinates.

Notation: `Ω = SeparableClosure F`, `U = inertiaFixedField F` the maximal
unramified extension inside `Ω`, `O = fixedFieldIntegers F` its valuation ring,
`ϖ = A.uniformizer`, `ϖ_e = B.root e` the chosen roots (`ϖ_e ^ e = ϖ` for `e`
prime to `p = ringChar k`), and `k̄ = AlgebraicClosure k`. The tame field is
`U ⊔ F(ϖ_e : e)`. The module uses the facts on roots of unity of order prime to
`p` and on the polynomials `X ^ e - ϖ` proved in
`Langlands.Endoscopy.Weighted.TameRootStage`.

## Unramified integers and the Krull topology

- `fixedFieldIntegers_ext`: elements of `O` are determined by their image in `Ω`.
- `mem_fixedFieldIntegers_of_pow_eq_one`: a root of unity of `U` lies in `O`.
- `unramifiedIntegerMap g`, `coe_unramifiedIntegerMap`: an automorphism `g` of
  `Ω` over `F` maps `O` to itself (it restricts to `U`, which is normal, and
  preserves the valuation of `Ω`).
- `isClosed_setOf_apply_eq`: `{g | g x = y}` is closed in `Gal(Ω/F)`; its
  complement is a union of cosets of the open stabilizer of `x`.

## The ratios `g(ϖ_e) / ϖ_e` and normality

- `TameFrame.tameField_le_iff`, `TameFrame.mem_fixingSubgroup_tameField`: the
  tame field lies in an intermediate field `E` exactly when `U` and all `ϖ_e`
  do; an automorphism fixes it exactly when it fixes `U` and all `ϖ_e`.
- `TameFrame.galRootRatio g e`: since `g(ϖ_e) ^ e = g(ϖ) = ϖ = ϖ_e ^ e`, the
  ratio `g(ϖ_e) / ϖ_e` is an `e`-th root of unity
  (`TameFrame.galRootRatio_pow_eq_one`). As `e` is prime to `p`, it lies in `U`
  and then in `O`. Lemmas: `TameFrame.coe_galRootRatio`,
  `TameFrame.apply_root_eq_mul` (`g(ϖ_e) = ratio · ϖ_e`),
  `TameFrame.galRootRatio_pow`, `TameFrame.galRootRatio_eq_of_apply_root`
  (the ratio is the unique `u ∈ O` with `g(ϖ_e) = u ϖ_e`), and
  `TameFrame.galRootRatio_pow_div` (for `e ∣ m`, the `m / e`-th power of the
  `m`-ratio is the `e`-ratio, from `ϖ_m ^ (m / e) = ϖ_e`).
- `TameFrame.normal_tameField`: every `g ∈ Gal(Ω/F)` maps the tame field into
  itself, because `g(U) = U` and `g(ϖ_e) = ratio · ϖ_e`; hence the tame field is
  normal over `F` (`IntermediateField.normal_iff_forall_map_le'`).

## The residue action in the coordinates of the frame

- `fixedFieldResidueInclusion_bijective`, `fixedFieldResidueEquiv`: the residue
  field of `O` is algebraically closed and the residue field of the integers of
  `Ω` is algebraic over it, so the inclusion of residue fields is an
  isomorphism.
- `TameFrame.extensionIntegersResidue`: the residue field of the integers of `Ω`
  identified with `k̄` through `B.residue`; `FieldFrame.baseIntegersResidue`: the
  residue field of `F` identified with `k` through `A.residue`;
  `TameFrame.extensionIntegersResidue_algebraMap`: the two are compatible.
- `TameFrame.residueGalEquiv`: the induced isomorphism of the residue Galois
  group with `Gal(k̄/k)` (`semilinearAutCongr`).
- `TameFrame.residueAut : Gal(Ω/F) →* Gal(k̄/k)`: the residue homomorphism
  `residueHom F Ω` followed by `TameFrame.residueGalEquiv`.
  `TameFrame.residueAut_apply`: if `g` maps `x ∈ O` to `y ∈ O`, then
  `residueAut g` maps the residue coordinate of `x` to that of `y`.
  `TameFrame.residueAut_eq_one_iff`: its kernel is the inertia subgroup
  `separableInertia F`. `TameFrame.residueAut_surjective`: it is surjective
  (`residueHom_surjective`).

## Compatible families of roots of unity

`tameRoots_component_pow`, `tameRoots_component_pow_div` and `tameRoots_ext`
unpack the subgroup `tameRootsSubgroup`; `mkTameRoots` and
`mkTameRoots_component` build an element of `TameRoots L p` from components
`z e` with `z e ^ e = 1` and `z m ^ (m / e) = z e` for `e ∣ m`.

## The correspondence

- `TameFrame.eq_of_residue_eq`, `TameFrame.exists_rootOfUnity_lift`: `e`-th
  roots of unity of `O` are determined by their residue coordinates, and every
  `e`-th root of unity of `k̄` is such a coordinate (Hensel's lemma, from
  `TameRootStage`).
- `TameFrame.realizes_iff`: let `σ` be an automorphism of the tame field and `g`
  any automorphism of `Ω` extending it. Then `τ` realizes `σ` exactly when
  `residueAut g = τ.gamma` and, for every `e`, the residue coordinate of
  `B.galRootRatio g e` is `τ.zeta.component e`. In one direction the witnesses
  `y` and `u` of `TameOperator.Realizes` are `unramifiedIntegerMap g x` and the
  ratio; in the other, `TameFrame.residueAut_apply` and
  `TameFrame.galRootRatio_eq_of_apply_root` identify them.
- `TameFrame.realizes_unique`: if `τ` realizes `σ₁` and `σ₂`, extend both to
  `g₁, g₂ ∈ Gal(Ω/F)` (`AlgEquiv.liftNormal`). By `TameFrame.realizes_iff`,
  `g₂⁻¹ g₁` has trivial residue action, so fixes `U`
  (`fixingSubgroup_inertiaFixedField`), and the two ratios at each `e` are
  `e`-th roots of unity of `O` with the same residue, so are equal and
  `g₂⁻¹ g₁` fixes every `ϖ_e`. Thus `g₂⁻¹ g₁` fixes the tame field and
  `σ₁ = σ₂`.
- `TameFrame.exists_realizes`: lift each `τ.zeta.component e` to an `e`-th root
  of unity `u_e ∈ O`, and consider the sets
  `T e = {g | residueAut g = τ.gamma} ∩ {g | g(ϖ_e) = u_e ϖ_e}` in `Gal(Ω/F)`.
  They are closed (the first is a coset of the closed inertia subgroup,
  `separableInertia_isClosed`), and `T m ⊆ T e` when `e ∣ m` (by
  `TameFrame.galRootRatio_pow_div` and uniqueness of lifts), so the family is
  directed by divisibility. Each `T e` is nonempty: pick `g₀` with
  `residueAut g₀ = τ.gamma`; the element `(u_e / ratio_e(g₀)) ϖ_e` is a root of
  the minimal polynomial `X ^ e - ϖ` of `ϖ_e` over `U`
  (`TameFrame.minpoly_root`), so some `s ∈ Gal(Ω/U)` sends `ϖ_e` to it
  (`minpoly.exists_algEquiv_of_root'`), and `s g₀ ∈ T e` since `s` lies in the
  inertia subgroup and fixes the ratio. By compactness of `Gal(Ω/F)`
  (`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`) some `g`
  lies in every `T e`; its restriction to the (normal) tame field is realized by
  `τ` by `TameFrame.realizes_iff`.
- `TameFrame.existsUnique_operator`: for `σ`, extend it to `g`; the pair
  `(residueAut g, (residue coordinates of B.galRootRatio g e)_e)` is a
  `TameOperator k` (compatibility from `TameFrame.galRootRatio_pow_div`) that
  realizes `σ`, and by `TameFrame.realizes_iff` any realizing pair has these
  coordinates.
- `tameOperatorStatement` assembles normality, existence with
  `TameFrame.realizes_unique`, and `TameFrame.existsUnique_operator`.
