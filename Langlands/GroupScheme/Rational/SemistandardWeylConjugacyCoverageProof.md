# Rationally conjugate semistandard Levis are Weyl conjugate

`Langlands.GroupScheme.semistandardWeylConjugacyCoverage` proves
`SemistandardWeylConjugacyCoverageStatement.{u}` (module
`Langlands.GroupScheme.Rational.SemistandardWeylTransporters`, see
[SemistandardWeylTransporters](SemistandardWeylTransporters.md)) at an
arbitrary universe `u`. It uses no hypothesis beyond those of the statement.

The statement: let `k` be a field, `G` a connected reductive group over
`Spec k`, `i : T ⟶ G` a maximal split torus, and `M`, `M'` two semistandard
Levis (`SemistandardSpectralLevi i`) with `hM : torusCentralizer i ≤ M`.
Suppose `M = M'.comap Int(g)` for a rational point `g ∈ G(k)`, that is,
`g M g⁻¹ = M'` on every test scheme (`SubgroupFunctor.IsRationallyConjugate`).
Then the quotient `SemistandardWeylConjugacyQuotient i M M' hM` is nonempty.
Equivalently, some class `w` in `relativeWeylGroup i` satisfies
`relativeWeylConjugateSubgroupFunctor i M hM w = M'`. The containment `hM` is
needed only to form the quotient; the proof does not use it.

## The argument

Since `range i ≤ M`, the conjugate torus `i ≫ Int(g)` lies in `M'`, and so
does `i`. Both are maximal split tori of `G`, hence of a connected reductive
closed representative of `M'`. Conjugacy of maximal split tori there gives a
rational point `a` of `M'` such that `n = a g` normalizes `i`. Then
`n M n⁻¹ = a M' a⁻¹ = M'`, and the class of `n` is the required Weyl
element. The module has two auxiliary lemmas and the main theorem.

### `range_comp_innerIso_le_of_eq_comap`

If `range i ≤ M` and `M = M'.comap Int(g)`, then
`range (i ≫ Int(g)) ≤ M'`. A point of the left side has the form
`y ≫ i ≫ Int(g)`. The point `y ≫ i` lies in `M`, so its image under
`Int(g)` lies in `M'` (`SubgroupFunctor.mem_comap`).

### `exists_mul_mem_normalizerPoints_of_closedSubgroup`

Let `jK : K ⟶ G` be a closed subgroup with `K` connected reductive. Let `i`
be a maximal split torus of `G` with `i = iK ≫ jK`, and let `s : T ⟶ K`
satisfy `s ≫ jK = i ≫ Int(g)`. Then some `m ∈ K(k)` makes `jK(m) * g` a
point of `normalizerPoints i`.

- `IsMaximalSplitTorus.of_comp` shows that `iK` is a maximal split torus of
  `K`. The conjugate `i ≫ Int(g)` is maximal split in `G` by
  `IsMaximalSplitTorus.comp_iso`, so `s` is maximal split in `K` as well.
- The first clause of `maximalSplitTorusConjugacy`, applied in `K`, gives
  `m ∈ K(k)` and `e : T ≅ T` with `s ≫ Int_K(m) = e ≫ iK`.
- `innerIso_mul_hom` gives `Int(jK(m) * g) = Int(g) ≫ Int(jK(m))`, and
  `innerIso_hom_comp` gives `Int_K(m) ≫ jK = jK ≫ Int(jK(m))`. Hence
  `i ≫ Int(jK(m) * g) = s ≫ jK ≫ Int(jK(m)) = s ≫ Int_K(m) ≫ jK
  = e ≫ iK ≫ jK = e ≫ i`.

So `jK(m) * g` is a normalizing point of `i`
(`IsNormalizingPoint`), through the automorphism `e`. The proof repackages
`e` as an isomorphism `T ≅ T` of commutative group schemes.

### `semistandardWeylConjugacyCoverage`

1. The rational conjugacy gives `g` with `M = M'.comap Int(g)`. The indices
   `p`, `p'` of `M`, `M'` give `range i ≤ M` and `range i ≤ M'`
   (`SemistandardSpectralIndex.torus_le_levi`).
2. `SemistandardSpectralIndex.isParabolicWithLeviAndRadical` for `p'` gives a
   parabolic subgroup `j : H ⟶ G` and a closed subgroup `l : K ⟶ H` with `K`
   connected reductive and `range (l ≫ j) = M'`. The composite `l ≫ j` is a
   closed subgroup (`IsClosedSubgroup.comp` with
   `IsParabolicSubgroup.isClosedSubgroup`). It is a monomorphism
   (`IsClosedSubgroup.mono_overHom`), so `M'.IsRepresentedBy (l ≫ j)`.
3. `IsMaximalSplitTorus.exists_lift` lifts `i` to `iK : T ⟶ K`. It also lifts
   the conjugate `i ≫ Int(g)` to `s : T ⟶ K`: this conjugate is maximal split
   by `IsMaximalSplitTorus.comp_iso` and lies in `M'` by the first lemma.
4. The second lemma, with `jK = l ≫ j`, gives `m ∈ K(k)` such that
   `n = a * g` lies in `normalizerPoints i`, where `a = (l ≫ j)(m)`. The point
   `a` lies in `M'(k)` because `range (l ≫ j) = M'`.
5. By `mk_mem_semistandardWeylConjugacySet_iff`, the class `[n]` lies in the
   equality carrier `semistandardWeylConjugacySet i M M' hM` when
   `M.comap Int(n)⁻¹ = M'`. Now `Int(n)⁻¹ = Int(n⁻¹) = Int(a⁻¹) ≫ Int(g⁻¹)`
   (`innerIso_inv_hom`, `mul_inv_rev`, `innerIso_mul_hom`). So
   `M.comap Int(n)⁻¹ = (M.comap Int(g)⁻¹).comap Int(a⁻¹)`
   (`SubgroupFunctor.comap_comp`). By `SubgroupFunctor.eq_comap_iso_iff`,
   `M.comap Int(g)⁻¹ = M'`. Since `a⁻¹ ∈ M'(k)`,
   `SubgroupFunctor.comap_innerIso_hom_eq_of_mem` gives
   `M'.comap Int(a⁻¹) = M'`.
6. The class of `[n]` in `SemistandardWeylConjugacyQuotient i M M' hM` is the
   required element.

## Sources

The argument is the standard one. Torus conjugacy is used inside the Levi
representative `K` through `maximalSplitTorusConjugacy`, the Library's form of
A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 20.9(ii)
(printed p. 228, PDF p. 239 of `borel-1991-linear-algebraic-groups-second`):
the maximal `k`-split tori of a connected reductive group are conjugate under
`G(k)`.
