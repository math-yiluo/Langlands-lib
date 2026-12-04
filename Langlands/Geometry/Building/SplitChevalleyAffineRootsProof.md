# Proof of the split affine-root and special-point criterion

The theorem `splitChevalleyAffineRoots` proves
`SplitChevalleyAffineRootsStatement`. Write `D` for the apartment
`SplitPinning.chevalleyApartment` and `o` for its point
`SplitPinning.chevalleyApartmentOrigin`. Every relative root `a` of the
pinned torus is the root `p.rootDatum.root t` of some index `t`, because the
supplied root datum has the relative roots as its roots
(`p.isRootDatum`). The proof uses the pinned root coordinate
`SplitPinning.chevalleyRootCoordEquiv`, a group isomorphism from the additive
group of `k` to the rational points of the root subgroup of `t`, together with
its value formula `SplitPinning.chevalleyApartmentOrigin_value`: the point
with coordinate `x` has value `ω x` at `o`.

## Affine-root levels

*Ordinary affine roots have attained levels.* For `ψ` in `D.affineRoots`,
`KPApartmentData.exists_rootDepthBoundary_of_affineRoot` gives a root `a`
with `ψ.linear = rootForm a` and a rational point `g` of the root group of
`a` whose value at `o` is `ψ o`. Write `g` as the image of a field element
`z` under the pinned coordinate. The value formula gives `ω z = ψ o`. Since
`ψ o` is a real number and `ω 0 = ⊤`, the element `z` is nonzero.

*Attained levels give ordinary affine roots.* Let `ψ.linear = rootForm a`
and `ω x = ψ o` with `x` in `k`. The point `g` with coordinate `x` lies in the
root group of `a` and has value exactly `ψ o` at `o`. By
`KPApartmentData.mem_affineRootGroup_iff` it lies in the affine root group
`U_ψ`. The split root datum is reduced, so `2a` is not a relative root
(`SplitPinning.hasNoHigherRoots`), and the doubled root group
`doubleRootGroupPoints a` is trivial by its definition. If `U_ψ` were
contained in the product `U_{ψ+} · U_{2a}(k)`, then `g` would lie in
`U_{ψ+}`. By `KPApartmentData.mem_affineRootGroupPlus_iff` its value at `o`
would then exceed `ψ o`, which contradicts the equality. Hence `ψ` satisfies
the defining condition of `KPApartmentData.affineRoots` (Kaletha–Prasad,
Definition 6.3.4). The nonvanishing of `x` is not needed in this direction.

## Specialness

Every ordinary affine root is nonconstant, since its linear part is
`rootForm a` and `BruhatTits.SpecialCompact.rootForm_ne_zero_of_split`
shows that this form is nonzero for a split torus. Thus
`AffineRootSystem.isSpecialPoint_iff_ker` reduces specialness to the
following. For each ordinary affine root `ψ` with linear part `rootForm a`,
some ordinary affine root vanishing at `o` has the same kernel. The
functional `KPApartmentData.affineFunctional a o 0` has linear part
`rootForm a` and value `0` at `o`. Since `ω 1 = 0`, the first part of the
proof shows that it is an ordinary affine root. It vanishes at `o` and has
the same linear part as `ψ`, so the kernels agree.

## Source

The statement is the split specialization of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Construction 6.1.17 and Proposition 6.1.19,
read through the ordinary affine-root criterion of Definition 6.3.4 and
§6.3.14 and the specialness conclusion of Proposition 6.4.11. The Lean proof
works directly from the Library definitions above. It does not follow the
book's general argument.
