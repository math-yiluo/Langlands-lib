# A conjugate of associated cocharacter data fixed by the roots of unity

The module `Langlands.Endoscopy.Weighted.FixedAssociatedConjugate` proves that a cocharacter with
the properties of `IsAssociatedCocharacterData` can be conjugated, by a rational point of its
unipotent subgroup, into the identity component of the fixed group of a tame action of `μ_m`.

## Setting

`k` is a field, `L` a separably closed field over `k` of characteristic `p`, and `m` a positive
integer with `m ≠ 0` in `k`. An action `a` of `μ_m` on an affine group `G` locally of finite type
over `k` gives, for each `m`-th root of unity `ξ ∈ L`, an automorphism `θ_ξ = rootTwist a ξ _` of
`G_L` (module `Langlands.Endoscopy.Weighted.RootsOfUnityTwist`). `X` lies in a grade
`grade a r`, and `φ : 𝔾_m ⟶ G_L` satisfies `IsAssociatedCocharacterData k L G X φ`.

## Results

- `baseChangeRootUnit_mul`, `rootPointAt_mul`, `rootTwist_mul_hom`: the point `i ↦ ξ ^ i` of
  `μ_m` is multiplicative in `ξ`, hence `θ_(ξ ξ') = θ_ξ ∘ θ_ξ'`.
- `rootsOfUnityTwist`, `rootsOfUnityTwist_mul`: the group `rootsOfUnity m L` acts on `G_L` by
  `c ↦ θ_c`.
- `exists_mem_unipotent_comp_rootTwist_fixed`: there is a rational point `w` of `U(φ)` such that
  `Int(w) ∘ φ` is fixed by `θ_ξ` for every `m`-th root of unity `ξ ∈ L`.
- `exists_identityComponent_comp_eq_innerIso`: if `j : C ⟶ G` represents the fixed subgroup of
  the action, then for such a `w` the cocharacter `Int(w) ∘ φ` factors through the base change of
  the identity component `C⁰`.

## Proof

Since `L` is separably closed and `m ≠ 0` in `L`, `L` has a primitive `m`-th root of unity, so
`rootsOfUnity m L` has order `m`, which is prime to `p`. For each of its elements `c`, the
automorphism `θ_c` multiplies `X_L` by `c ^ r` (`targetMapLinear_rootTwist_of_mem_grade`), a
unit. The third property of `IsAssociatedCocharacterData` gives a rational point `g` of `P(φ)`
with `θ_c ∘ φ = Int(g) ∘ φ`, and `Dynamic.exists_mem_unipotent_comp_innerIso_hom_eq` replaces `g`
by a rational point `u_c` of `U(φ)`. The tame fixed-point theorem
`Dynamic.exists_mem_unipotent_comp_innerIso_hom_fixed_of_coprime`, applied to the action
`c ↦ θ_c`, gives `w`. Every `m`-th root of unity `ξ ∈ L` is an element of `rootsOfUnity m L`
(`rootsOfUnity.mkOfPowEq`), so `Int(w) ∘ φ` is fixed by every `θ_ξ`. The factorization through
`C⁰` is `exists_comp_eq_of_comp_rootTwist_of_isSepClosed`.

The argument is the first step of the descent of associated cocharacters in Waldspurger,
*Endoscopie et changement de caractéristique*, proofs of Lemmes 2.9.2 and 2.10.2, where the
cocharacter attached to a nilpotent element of a grade is chosen invariant under the action of
`μ_m`.
