# Speciality and finite extension of the ground field

Module `Langlands.Correspondence.Laumon.GmBaseChangeSpecial`. The theorem
`Langlands.Henniart.Laumon.gmBaseChangeSpecial` proves
`Langlands.Henniart.Laumon.GmBaseChangeSpecialStatement`, which is stated in
`Langlands.Correspondence.Laumon.CanonicalExtensionReduction`.

Take a finite extension `k₁` of a finite field `k`, an end `e`, and a lisse sheaf `F` on `𝔾_m`
over `k` on whose stalk at `gmEndPoint k e` the special cover kernel
`coverKernel (gmEndPoint k e) (specialCover k e)` acts trivially. Then the special cover kernel
over `k₁` acts trivially on the stalk at `gmEndPoint k₁ e` of the pullback of `F` along
`gmBaseChange k k₁ : 𝔾_{m,k₁} ⟶ 𝔾_{m,k}`.

The source is Katz 1986, Lemma 1.3.2, (1) ⇒ (3), pp. 74–75: the base change of a special cover
to an extension of the ground field is special, because the geometric monodromy group and
tameness at the opposite end are invariant under extension of the ground field. Special covers
are defined in (1.3.1), p. 74, which also notes that a subgroup of a finite group with a unique
Sylow `p`-subgroup has a unique Sylow `p`-subgroup. The proof implemented here has two parts. The
first is this fact on covers, `specialCover_pullback_gmBaseChange`; it uses only that the
geometric monodromy group of the base change embeds into that of the cover, not that the two are
equal. The second passes from covers to sheaves. The monodromy over `k` is taken at geometric
points with values in the algebraic closure of `endGenericClosure k`, and the monodromy over `k₁`
at points with values in the algebraic closure of `endGenericClosure k₁`. The two are compared by
the module `Langlands.Sheaf.LisseMonodromyFieldChange`. Finiteness of `k` and `k₁` is not used:
every lemma below holds for an arbitrary extension of fields.

## Group theory

`Langlands.GroupTheory.subsingleton_sylow_map_toPermHom_of_equivariant`: let groups `A`, `A'` act
on sets `X`, `X'`, with subgroups `N ≤ A` and `N' ≤ A'`, a bijection `e : X' ≃ X` and a map
`ψ : A' → A` sending `N'` into `N`, such that `e (a • x) = ψ a • e x` for `a ∈ N'`. If the image
of `N` in the permutations of `X` has a unique Sylow `p`-subgroup, so does the image of `N'` in
the permutations of `X'`. Conjugation by `e` embeds the second image into the first, and a
subgroup of a group with a unique Sylow `p`-subgroup has a unique Sylow `p`-subgroup
(`subsingleton_sylow_of_injective`).

## Paths and fundamental groups

Namespace `AlgebraicGeometry.Scheme.FiniteEtale`.

- `pathEquiv γ E`: the bijection of the fibres of a finite étale `E` underlying a path `γ`
  between the fibre functors at two geometric points, with values in possibly different fields.
- `pullbackPathHom_pullbackPathHom_eq_one`: if `f ≫ g = f' ≫ g'` and an element of the
  fundamental group at a point `y` has trivial image under `f'`, then its image under `f` has
  trivial image under `g`. This is the functoriality `pullbackPathIso_comp` of the induced maps
  on paths.

## Cover kernels and the geometric fundamental group

Namespace `Langlands.Henniart.Laumon`. Let `γ` be a path from a geometric point `t'` to a
geometric point `t`, with values in possibly different separably closed fields.

- `autMulEquivOfIso_mem_coverKernel_of_fields`: conjugation by `γ`
  (`Aut.autMulEquivOfIso γ`) carries the cover kernel at `t'` of a property of covers into the
  cover kernel at `t`.
- `autMulEquivOfIso_mem_gmGeometricSubgroup`: on `𝔾_m` over a field `k`, conjugation by `γ`
  carries `gmGeometricSubgroup k t'` into `gmGeometricSubgroup k t`, by the compatibility of
  `pullbackPathIso'` with composition and inversion of paths.
- `subsingleton_sylow_gmGeometricMonodromyGroup_of_path`: if the geometric monodromy group of a
  cover `E` at `t` has a unique Sylow `p`-subgroup, so has the one at `t'`. This is the
  group-theoretic lemma for `ψ` the conjugation by `γ` and `e = pathEquiv γ E`.

## Base change of special covers

Let `k₁` be an extension of a field `k`.

- `pullbackPathHom_gmBaseChange_mem_gmGeometricSubgroup`: the map of fundamental groups induced
  by `gmBaseChange k k₁` sends the geometric fundamental group over `k₁` into the one over `k`.
  This is `pullbackPathHom_pullbackPathHom_eq_one` for the square
  `gmBaseChange k k₁ ≫ gmStructure k = gmStructure k₁ ≫ Spec (k → k₁)`
  (`gmBaseChange_comp_gmStructure`).
- `specialCover_pullback_gmBaseChange`: the pullback along `gmBaseChange k k₁` of a cover `E`
  special relative to `e` is special relative to `e`. Tameness at the opposite end is
  `isTameCoverAt_pullback_gmBaseChange`. The fields `k` and `k₁` have the same characteristic
  `p`. By `gmEndPoint_comp_gmBaseChange`, the point `gmEndPoint k₁ e ≫ gmBaseChange k k₁` is
  `gmEndPoint k e` precomposed with `Spec` of `endAlgClosureMap k k₁`, so
  `UniversalCover.precompPath` gives a path between them, and by
  `subsingleton_sylow_gmGeometricMonodromyGroup_of_path` the geometric monodromy group of `E` at
  `gmEndPoint k₁ e ≫ gmBaseChange k k₁` has a unique Sylow `p`-subgroup. The group-theoretic
  lemma then applies with `ψ = pullbackPathHom (gmBaseChange k k₁) (gmEndPoint k₁ e)` and `e`
  the bijection `pullbackFiberIso` between the fibre of the pullback at `gmEndPoint k₁ e` and
  the fibre of `E` at the composite point, which is equivariant by
  `pullbackFiberIso_hom_app_smul`.
- `pullbackPathHom_gmBaseChange_mem_coverKernel`: the map of fundamental groups induced by
  `gmBaseChange k k₁` sends the special cover kernel over `k₁` at `gmEndPoint k₁ e` into the
  special cover kernel over `k` at `gmEndPoint k₁ e ≫ gmBaseChange k k₁`. An element of the
  first kernel acts trivially on the fibre of the pullback of a special cover, which is special,
  and `pullbackFiberIso` is equivariant.

## From covers to sheaves

- `rep_eq_self_of_mem_coverKernel_of_fieldChange`: let `Y` be a locally Noetherian,
  quasi-compact, regular, connected scheme, `Ω` and `Ω₁` fields, `a : Spec Ω̄₁ ⟶ Spec Ω̄`,
  `t : Spec Ω̄ ⟶ Y` and `s = a ≫ t`. If the cover kernel at `t` of a property of covers acts
  trivially on the stalk at `t` of a lisse sheaf through `universalLisseMonodromy ℓ Y Ω`, then
  the cover kernel at `s` acts trivially on the stalk at `s` through
  `universalLisseMonodromy ℓ Y Ω₁`. This combines
  `AlgebraicGeometry.ProEtale.rep_eq_self_of_fieldChange` with
  `autMulEquivOfIso_mem_coverKernel_of_fields` for the path `(precompPath a t).symm`.
- `gmBaseChangeSpecial`: let `g` be in the special cover kernel over `k₁`. By the compatibility
  of the monodromy with pullback (weil-conjectures's `isCompatible_universalLisseMonodromy` and
  `LisseMonodromy.IsCompatible.rep_apply`), the action of `g` on the stalk of the pullback of `F`
  at `gmEndPoint k₁ e` corresponds, under `upperStarStalkLinearEquiv`, to the action of
  `pullbackPathHom (gmBaseChange k k₁) (gmEndPoint k₁ e) g` on the stalk of `F` at
  `gmEndPoint k₁ e ≫ gmBaseChange k k₁`, for the monodromy at points with values in the
  algebraic closure of `endGenericClosure k₁`. That element lies in the special cover kernel
  over `k` at this point by `pullbackPathHom_gmBaseChange_mem_coverKernel`, and acts trivially
  by `rep_eq_self_of_mem_coverKernel_of_fieldChange` with `a` the `Spec` of
  `endAlgClosureMap k k₁` and `t = gmEndPoint k e`.

`gmBaseChangeSpecial` depends only on `propext`, `Classical.choice` and `Quot.sound`.
