# Central extensions from commuting groups of permutations

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CommutingActions`
isolates the group-theoretic device of Matsumoto, *Sur les sous-groupes arithmétiques des
groupes semi-simples déployés* (Ann. Sci. ÉNS 1969), §6 (printed p. 40, PDF p. 41) and §7
(printed pp. 43–46, PDF pp. 44–47). There Matsumoto builds a central extension of a
Chevalley group out of two commuting groups of permutations of a set lying over the group:
the group `E` of left operators is defined in §6 (printed p. 40), the group `E*` of right
operators is obtained from it by the inversion of the set in §7 (printed pp. 43–44), and at
the end of the commutation argument (printed p. 46) the two groups commute; since both are
transitive, `E` acts simply transitively. This module states and proves the abstract
version, with no reference to Chevalley groups. It uses only the transitivity of the right
group, which makes the left group act freely.

## The setting

A commutative group `A` acts on a set `S`, and `p : S → G` is a map to a group. The
structure `FibreData p` records three facts:

- `p` is constant on `A`-orbits;
- two points with the same image differ by an element of `A`;
- the action is free.

So the fibres of `p` are exactly the free `A`-orbits. The subgroup `coveringPerms p` of
`Equiv.Perm S` consists of the permutations that commute with the action of `A` and cover a
left translation of `G`, that is, `p (e s) = g * p s` for some `g` and all `s`. The
translation is read off at a base point `s₀` by the homomorphism `coveredTranslation s₀`.
Its defining identity holds at every point (`coveredTranslation_spec`). The permutation
`smulPerm a` of an element `a ∈ A` lies in `coveringPerms p` and covers the identity
(`smulPerm_mem_coveringPerms`).

## The device

`commute_closure` says that if two sets of group elements commute elementwise, the
subgroups they generate commute elementwise. The proof uses centralizers.
`eq_one_of_commute_of_fixes` and `eq_one_of_fixes` say: a permutation that commutes with
every element of a group `R` transitive on `S`, and fixes one point, is the identity. Indeed
every point is `r s₀` for some `r ∈ R`, and `e (r s₀) = r (e s₀) = r s₀`. Consequently two
elements of a group `L` commuting with `R` that agree at one point are equal
(`eq_of_apply_eq`): evaluation at any point is injective on `L`, that is, `L` acts freely on
`S`. If `L` is transitive as well, it acts simply transitively; the module does not use
this.

## The extension

Now let `L ≤ coveringPerms p` contain all `smulPerm a`, and let `L` commute elementwise with
a transitive group `R`.

- `inclusionHom L hA : A →* L` is the corestriction of `a ↦ smulPerm a`. It is injective
  (`inclusionHom_injective`): if `smulPerm a` is trivial it fixes a point, and freeness
  gives `a = 1`.
- Its image is central (`inclusionHom_range_le_center`), because every element of
  `coveringPerms p` commutes with the action of `A`.
- `projectionHom L hLcov s₀ : L →* G` is the covered translation, and
  `projectionHom_spec` gives `p (l s) = projectionHom l * p s`.
- `projectionHom_ker` identifies the kernel with the image of `A`. An element covering
  the identity maps `s₀` into its own fibre, so `l s₀ = a • s₀` for some `a ∈ A` by
  `FibreData`. Then `l` and `smulPerm a` are two elements of `L` agreeing at `s₀`, so
  freeness (`eq_of_apply_eq`) gives `l = smulPerm a`. Conversely `smulPerm a` covers the
  identity because `p` is constant on orbits.

Thus `1 → A → L → G` is a central extension of the image of `projectionHom`. Its range is
identified later, for Matsumoto's set, in `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Extension`.
