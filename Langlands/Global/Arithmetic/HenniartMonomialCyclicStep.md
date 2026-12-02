# Weak base change of a monomial class along a prime cyclic step

Module `Langlands.Global.Arithmetic.HenniartMonomialCyclicStep`. The two group lemmas are in
the root namespace (`DoubleCoset.nat_card_quotient_of_le_of_normal`) and in
`Langlands.Global.GeneralPosition` (`index_conjugate_subgroupOf_of_normal`); the rest is in
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup`.

Let `F ⊆ E, D ⊆ L` be number fields with `L/F` Galois and `E/F` Galois of prime degree `ℓ`,
`c` a class family with `h : FundamentalClass.Restriction c`, and `W_{L/X}` the relative Weil
group `RelativeWeilGroup c X L`. For a Hecke character `ξ` of `D`, the module
`HenniartMonomialMackey` decomposes the restriction to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` into Mackey constituents
`mackeyReciprocityConstituent c F E D L h ξ g`. This module shows that cuspidal classes over
`E` attached to these constituents form a weak base change of a weak automorphic induction of
`ξ`, whether or not `E` lies in `D`.

## Results

- `DoubleCoset.nat_card_quotient_of_le_of_normal`: if `H ≤ K ≤ G` with `K` normal, the
  double cosets `H \ G / K` are in bijection with `G / K`, so there are `[G : K]` of them.
- `GeneralPosition.index_conjugate_subgroupOf_of_normal`: for `K` normal in `G`, the
  subgroups `g H g⁻¹ ∩ K` of `K` all have the index of `H ∩ K` in `K`.
- `normal_range_restrictionInclusion`: the image of `W_{L/E}` in `W_{L/F}` is normal.
- `rank_mackeyReciprocityConstituent`: all Mackey constituents have the dimension of the
  constituent at `g = 1`.
- `nat_card_doubleCoset_eq_one_or_finrank`: there is one double coset
  `W_{L/D} \ W_{L/F} / W_{L/E}` or there are `[E : F]` of them.
- `exists_isWeakBaseChangeOf_mackeyConstituents` (the step). Assume `F` totally complex, the
  adelic quotients of `F` and `E` compact, `c` arithmetic (`IsArithmeticClassFamily c`),
  `[E : F]` prime, and `ξ` unitary and relatively regular over `F`
  (`Harris.IsRelativelyRegular F ξ`). Let `π` over `F` be a weak automorphic induction of
  `ξ`, and let `πE g`, for `g ∈ W_{L/F}`, be positive-rank cuspidal classes over `E`, each
  unitarizable and weakly associated with the Mackey constituent at `g`
  (`IsWeaklyAssociatedClass`). Then there are `k` and `x : Fin k → W_{L/F}` with `k = 1` or
  `k = [E : F]`, all `πE (x i)` of the same rank, such that the isobaric sum of the
  `πE (x i)` is unitary and a weak base change of `π` (`IsobaricData.IsWeakBaseChangeOf`,
  with `π` read as isobaric data by `IsobaricData.ofCuspidal`).

## Proofs

*Counting.* If the image of `E` lies in that of `D`, the image `H` of `W_{L/D}` lies in the
image `K` of `W_{L/E}` (`range_restrictionInclusion`), and the double cosets are the cosets
of `K`, of number `[E : F]` (`index_range_restrictionInclusion`). Otherwise
`exists_mul_eq_of_not_forall_mem_range` (module
`HenniartMonomialCyclicTransferNonContainedCase`) writes every element of `W_{L/F}` as a
product of an element of `H` and one of `K`, so there is one double coset. The constituent at
`g` is induced from the character line on `g⁻¹ H g ∩ K` (`rank_induce`), and its dimension is
the index of that subgroup in `K`, the same for all `g` by
`index_conjugate_subgroupOf_of_normal`.

*The step.* `exists_mackey_reciprocity_decomposition` (module `HenniartMonomialMackey`)
gives representatives `x` of the double cosets, indexed by `Fin k` through a bijection, and
an equivalence of the restriction of `I = Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` with the direct
sum of the constituents at the `x i`. So `k` is the number of double cosets, which is `1` or
`[E : F]`. Equality of ranks follows from `rank_mackeyReciprocityConstituent` and the rank
clause of weak association. Unitarity of the sum is the unitarizability of its members. The
Library's `weakInductionAssociation` makes `I` weakly associated with `π`, and
`isWeaklyAssociatedIsobaric_ofCuspidal_iff` reads this for `IsobaricData.ofCuspidal π`.
`isWeaklyAssociatedIsobaric_directSum` (module `RelativeWeilDirectSumAssociation`) makes the
direct sum of the constituents weakly associated with the isobaric sum of the `πE (x i)`,
hence also the restriction of `I`. Finally
`IsWeaklyAssociatedIsobaric.isWeakBaseChangeOf_of_restrict` (module
`RelativeWeilBaseChangeAssociation`, with the Library's `localRelativeWeilMapTower`) turns
the two associations, of `I` with `π` and of its restriction with the isobaric sum, into the
weak base change.

## Source

The decomposition of the restriction is Mackey's formula (J.-P. Serre, *Linear
representations of finite groups*, 1977, §7.3, Proposition 22). Weak base change is the
condition on unramified components of J. Arthur and L. Clozel, *Simple algebras, base change,
and the advanced theory of the trace formula*, Ann. of Math. Studies 120 (1989), Chapter III,
Definition 1.1, p. 199. The association of the induced representation with a weak
automorphic induction is the setting of G. Henniart, *Une preuve simple des conjectures de
Langlands pour GL(n) sur un corps p-adique*, Invent. Math. 139 (2000), §3.4, p. 449. The
module serves the induction in the proof of Proposition 4.8 of M. Harris, *The local
Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*, Invent. Math. 134 (1998),
pp. 201–203, where the restriction of a monomial representation to a prime cyclic extension
is computed by Mackey's formula; the step is derived, and it assumes the cuspidal classes
attached to the constituents rather than constructing them.
