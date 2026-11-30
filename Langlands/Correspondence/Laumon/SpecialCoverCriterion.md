# A criterion for special covers

Katz (1986), (1.3.1), p. 74, calls a finite étale covering of `𝔾_m` special when it is tame at
zero and its geometric monodromy group has a unique `p`-Sylow subgroup; in the Library,
`specialCover k e E` asks that `E` be tame at `e.opposite` and that
`gmGeometricMonodromyGroup k (gmEndPoint k e) E` have a unique Sylow `ringChar k`-subgroup
(`Langlands.Correspondence.Laumon.SpecialCovers`). Katz's Lemma (1.3.2), pp. 74–75, shows that
a covering is special when its inverse image under an `N`-th power map, `N` prime to `p`, and a
finite Galois extension of constants containing the `N`-th roots of unity extends to a finite
étale covering of the affine line with `p`-group monodromy (conditions 4) and 8) of the lemma).

The module `Langlands.Correspondence.Laumon.SpecialCoverCriterion` proves a criterion of this
kind for the uniqueness of the Sylow subgroup, in the form used with fibre functors: a cover `E`
has geometric monodromy with a unique Sylow `p`-subgroup as soon as there is a cover `P`, tame
at `0` and at `∞`, such that every automorphism of the fibre functor acting trivially on the
fibre of `P` has a `p`-power power acting trivially on the fibre of `E`. The proof is derived and
follows no source: it uses a hypothesis on the tame fundamental group, which is the last clause
of `TamePuncturedLineEquivalenceStatement` (`Langlands.Correspondence.Laumon.TameCovers`).

## Statements

- `subsingleton_sylow_of_fixed_pow_mem`: let `p` be a prime, `G` a group, `N` a subgroup of `G`
  that is a `p`-group and `M : ℕ` with `p ∤ M`. If `x ^ M ∈ N` for every `x : G`, then `G` has at
  most one Sylow `p`-subgroup (`Subsingleton (Sylow p G)`).
- `subsingleton_sylow_map_of_fixed_pow_mem`: let `p` be a prime, `t : G →* H` a homomorphism of
  groups, `A` and `K` subgroups of `G` and `M : ℕ` with `p ∤ M`. If every `g ∈ K` has a power
  `g ^ p ^ m` in the kernel of `t` and `g ^ M ∈ K` for every `g ∈ A`, then the subgroup `A.map t`
  of `H` has at most one Sylow `p`-subgroup.

For the next two statements `k` is a finite field in a universe `u`, `p = ringChar k`, `e` is an
end, `F` is the fibre functor at `gmEndPoint k e` on the finite étale covers of `gmOpen k`,
`fiberKernel F X` is the group of automorphisms of `F` acting trivially on `F.obj X`, and the
hypothesis `hT4` is: for every `g` in `gmGeometricSubgroup k (gmEndPoint k e)` there is `σ` in
`(endUnramifiedField k).fixingSubgroup` such that `g⁻¹ * gmLocalMonodromy k e σ` acts trivially
on the fibre of every cover tame at `.zero` and at `.infinity` (membership in `coverKernel`).

- `subsingleton_sylow_gmGeometricMonodromyGroup_of_tame_level`: assume `hT4`. Let `P` be a cover
  tame at `.zero` and at `.infinity` and `E` a cover such that every `g ∈ fiberKernel F P` has a
  power `g ^ p ^ m` in `fiberKernel F E`. Then
  `gmGeometricMonodromyGroup k (gmEndPoint k e) E` has at most one Sylow `p`-subgroup.
- `specialCover_of_tame_level`: if moreover `E` is tame at `e.opposite`, then
  `specialCover k e E`.

## Proofs

- `subsingleton_sylow_of_fixed_pow_mem`: let `Q` be a Sylow `p`-subgroup and `x ∈ Q`. Then
  `x ^ p ^ a = 1 ∈ N` for some `a` and `x ^ M ∈ N`, and `p ^ a` and `M` are coprime, so `x ∈ N`
  (`mem_of_pow_mem_of_coprime`, `Langlands.Correspondence.Laumon.TameExtendOverOrigin`). Hence
  every Sylow `p`-subgroup is contained in the `p`-group `N`, and two Sylow `p`-subgroups
  contained in a common `p`-subgroup are equal (`sylow_eq_of_le_isPGroup`,
  `Langlands.GroupTheory.UniqueSylow`).
- `subsingleton_sylow_map_of_fixed_pow_mem`: apply the previous statement to the group `A.map t`
  and its subgroup of the elements of `(A ⊓ K).map t`. This subgroup is a `p`-group by the
  hypothesis on `K`, and it contains `(t g) ^ M = t (g ^ M)` for `g ∈ A`, as `g ^ M ∈ A ⊓ K`.
- `subsingleton_sylow_gmGeometricMonodromyGroup_of_tame_level`: the geometric monodromy group is
  the image of `A = gmGeometricSubgroup k (gmEndPoint k e)` under the homomorphism `t` from
  `Aut F` to the permutations of `F.obj E`, whose kernel is `fiberKernel F E`; take
  `K = fiberKernel F P`. The cover `P` is tame at `e`
  (`isTameCoverAt_zero_and_infinity_iff`), so the subgroup of the `σ` whose local monodromy acts
  trivially on the fibre of `P` is open and contains the wild inertia, and there is `M` prime to
  `p` with `gmLocalMonodromy k e σ ^ M ∈ K` for every `σ` in the inertia group
  (`exists_tame_exponent_of_endWildInertia_le`, `Langlands.Correspondence.Laumon.EndTameGalois`).
  For `g ∈ A`, `hT4` gives `g = v * gmLocalMonodromy k e σ` with `σ` in the inertia group and
  `v ∈ K` (as `P` is tame at `0` and `∞` and `K` is normal), so `g ^ M ∈ K`
  (`mul_pow_mem_of_pow_mem`, `Langlands.GroupTheory.UniqueSylowElements`).
- `specialCover_of_tame_level`: the two conditions of the definition.
