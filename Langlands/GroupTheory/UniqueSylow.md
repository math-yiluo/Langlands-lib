# Groups with a unique Sylow `p`-subgroup

The module `Langlands.GroupTheory.UniqueSylow` proves that groups with a unique Sylow
`p`-subgroup, expressed as `Subsingleton (Sylow p G)`, are closed under the operations that
occur for monodromy groups of finite covers. Mathlib's `Sylow p G` is always nonempty, so
`Subsingleton (Sylow p G)` says that there is exactly one Sylow `p`-subgroup. For a finite group
and `p` prime, this is the same as saying that a Sylow `p`-subgroup is normal
(`Sylow.normal_of_subsingleton`, `Sylow.unique_of_normal`). Katz (1986, (1.3.1)–(1.3.3),
pp. 74–76) uses this condition on geometric monodromy groups to define special coverings of
`𝔾_m`.

## Statements

All statements are in the namespace `Langlands.GroupTheory`.

- `le_sylow_of_subsingleton`: if `Sylow p G` is a subsingleton, every `p`-subgroup of `G` lies in
  the Sylow `p`-subgroup `P`.
- `sylow_eq_of_le_isPGroup`: two Sylow `p`-subgroups contained in a common `p`-subgroup are equal.
- `subsingleton_sylow_of_injective`: if `G` has a unique Sylow `p`-subgroup and `f : H →* G` is
  injective, then `H` has a unique Sylow `p`-subgroup.
- `subsingleton_sylow_subgroup` and `subsingleton_sylow_of_mulEquiv` are the special cases of a
  subgroup and of an isomorphism.
- `subsingleton_sylow_prod`: if `G₁` and `G₂` each have a unique Sylow `p`-subgroup, so does
  `G₁ × G₂`.
- `subsingleton_sylow_zero`: every group has a unique Sylow `0`-subgroup.
- `subsingleton_sylow_of_surjective`: if `p` is prime or zero, `G` is finite with a unique Sylow
  `p`-subgroup and `f : G →* H` is surjective, then `H` has a unique Sylow `p`-subgroup.
- `subsingleton_sylow_range_of_ker_le`: suppose `p` is prime or zero, `f₁ : G →* H₁` and
  `f₂ : G →* H₂` map to finite groups, and their ranges have unique Sylow `p`-subgroups. Then
  every `f : G →* H` with `ker f₁ ⊓ ker f₂ ≤ ker f` has a range with a unique Sylow `p`-subgroup.

The hypothesis "`p` prime or zero" covers the characteristic of a field
(`CharP.char_is_prime_or_zero`). Characteristic zero needs no separate argument: by Mathlib's
definition every element `g` of a group satisfies `g ^ 0 ^ 1 = 1`, so every group is a `0`-group
and `⊤` is its only Sylow `0`-subgroup.

## Proofs

- **Injective maps.** Let `Q` and `Q'` be Sylow `p`-subgroups of `H`. The image of `Q` lies in a
  Sylow subgroup `P` of `G`, and the image of `Q'` lies in `P` by uniqueness. So the image of
  `Q ⊔ Q'` lies in `P` and is a `p`-group. Since `f` is injective, `Q ⊔ Q'` is isomorphic to that
  image (`Subgroup.equivMapOfInjective`), so it is a `p`-group. Both `Q` and `Q'` are maximal
  among `p`-subgroups and lie in `Q ⊔ Q'`, hence they are equal (`sylow_eq_of_le_isPGroup`).
- **Products.** Let `P₁` and `P₂` be the Sylow subgroups. Then `P₁.prod P₂` is a `p`-group: for
  each element `(g₁, g₂)` of `P₁.prod P₂` choose `a` and `b` with `g₁ ^ p ^ a = 1` and
  `g₂ ^ p ^ b = 1`; then `(g₁, g₂) ^ p ^ (a + b) = 1`. Every Sylow subgroup `Q` of the product
  projects to `p`-subgroups of `G₁` and `G₂`, which lie in `P₁` and `P₂`. So `Q ≤ P₁.prod P₂`, and
  maximality again gives uniqueness.
- **Surjections.** For `p` prime, every Sylow subgroup of `H` is the image of a Sylow subgroup of
  the finite group `G` (`Sylow.mapSurjective_surjective`), and `G` has only one. For `p = 0`,
  apply `subsingleton_sylow_zero`.
- **Images.** Let `φ = (f₁.rangeRestrict).prod (f₂.rangeRestrict)`, a map `G →* f₁.range × f₂.range`.
  The product has a unique Sylow subgroup, so do its subgroup `φ.range` and the isomorphic group
  `G ⧸ ker φ`, and this quotient is finite. The hypothesis gives `ker φ = ker f₁ ⊓ ker f₂ ≤ ker f`,
  so `G ⧸ ker f` is a surjective image of `G ⧸ ker φ`. Finally `f.range` is isomorphic to
  `G ⧸ ker f` (`QuotientGroup.quotientKerEquivRange`).
