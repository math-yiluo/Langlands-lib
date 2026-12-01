# A perverse complex lisse at the closed points of an open

The module `Langlands.Correspondence.Laumon.PerverseLisseOpenProof` proves
`Langlands.Henniart.Laumon.PerverseLisseOpenStatement` of the module
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`, as the theorem
`Langlands.Henniart.Laumon.perverseLisseOpen`.

Let `X` be a smooth curve over a finite field `k` (an integral scheme, separated, quasi-compact,
locally of finite type and smooth of relative dimension `1` over `k`) and `K` a bounded
constructible complex on `X` whose Weil realization is perverse
(`WeilComplex.IsCurvePerverse`). The statement says: if `K` is lisse at every closed point of
an open `U` (`IsLisseAtPoint`: all cohomology sheaves are lisse on a common neighbourhood of
the point), then every cohomology sheaf `𝓗ⁱK` (`curveCohomologySheaf`) is lisse on `U` and is
zero on `U` for `i ≠ -1`; and if `K` is lisse at every closed point of `X`, the same holds on
`X`. This is how the proof of Laumon's Corollaire (2.3.1.2) and (2.3.1.3) (G. Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), pp. 157–159) passes from lissity at the closed points to the open of
lissity of a perverse sheaf, as in Lemme (2.2.1.1), p. 155.

## Contents

| Declaration | Content |
| --- | --- |
| `isAdicLisseSheaf_upperStar_ι_of_forall` | a sheaf on `C` is lisse on an open `U` if every point of `U` has an open neighbourhood in `C` on which it is lisse |
| `exists_finitePoint_specializes` | every point `x` of an open `U` of `X` specializes to a closed point of `U` |
| `exists_opens_isAdicLisseSheaf_of_isLisseAtPoint` | if `K` is lisse at the closed points of `U`, each point of `U` has a neighbourhood on which `𝓗ⁱK` is lisse |
| `stalkDimension_eq_zero_of_mem_finitePointsComplement` | for perverse `K` and `i ≠ -1`, the stalk of `𝓗ⁱ` at a closed point outside the finite support of `𝓗⁰` is zero |
| `isZero_upperStar_ι_of_stalkDimension_eq_zero` | a cohomology sheaf lisse on an irreducible open `U` vanishes on `U` if its stalk at one closed point of `U` does |
| `perverseLisseOpen_opens` | the clause of the statement for an open `U` |
| `perverseLisseOpen_top` | the clause of the statement for `X` |
| `perverseLisseOpen` | `PerverseLisseOpenStatement` |

## Proof

**Lissity.** Let `x` be a point of `U`. The set `U ∩ closure {x}` is locally closed and
contains `x`. Since `X` is locally of finite type over a field, its underlying space is
Jacobson, so this set contains a closed point `z` (`nonempty_inter_closedPoints`); closed points
of `X` are exactly its points with finite residue field
(`Scheme.Hom.finitePoints_eq_closedPoints`). The point `x` specializes to `z`. By hypothesis `K`
is lisse at `z`, on an open `V ∋ z`; an open containing `z` contains every generization of `z`,
so `x ∈ V`. Hence every point of `U` has an open neighbourhood `V` in `X` with each `𝓗ⁱK` lisse
on `V`. Lissity is Zariski local
(`AlgebraicGeometry.ProEtale.IsAdicLisseSheaf.of_forall_exists_opens` of weil-conjectures):
the open `U ∩ V` of `U` is the preimage of `V`, the inclusion `U ∩ V → X` factors through `V`
(`morphismRestrict_ι`), and the pullback of a lisse sheaf is lisse. So `𝓗ⁱK` is lisse on `U`.
On `X` the same argument applies with `U = X`, and `of_forall_exists_opens` directly gives
lissity on `X`.

**Vanishing outside degree `-1`.** Let `i ≠ -1`. If `U` is empty, the sheaf on `U` is zero
(`isZero_adicSheaf_of_isEmpty`). Otherwise `U` is irreducible, as a nonempty open of the
integral scheme `X`. Perversity says that `𝓗ⁱ` of the Weil realization is zero for `i ∉ {-1, 0}`
and that `𝓗⁰` has finite support. The complement `V` of that finite set of closed points
(`finitePointsComplement`) is open and contains the generic point of `X`
(`genericPoint_notMem_image_finitePoints`), which also lies in the nonempty open `U`. So `U ∩ V`
is a nonempty open and contains a closed point `z` (`exists_finitePoint_mem`). At `z` the
geometric stalk of `𝓗ⁱ` vanishes: for `i = 0` because `z` is outside the support
(`stalkDimension_eq_zero_iff`), otherwise by `stalkDimension_eq_zero_of_isCurvePerverse`. The
stalk dimension at `z` is the dimension of the geometric stalk of `𝓗ⁱK` at a geometric point
`s` of `X` over `z` (`stalkDimension_eq_finrank_geometricStalkFunctor`). The point `s` factors
through `U` (`exists_comp_ι_eq`), so the restriction of `𝓗ⁱK` to `U` has a zero geometric
stalk (`finrank_geometricStalkFunctor_comp`). A lisse sheaf on an irreducible scheme with one
zero geometric stalk is zero
(`AlgebraicGeometry.ProEtale.IsAdicLisseSheaf.isZero_iff_finrank_geometricStalkFunctor_eq_zero`
of weil-conjectures). On `X` the closed point `z` is taken in `V`, and the same criterion
applies on `X`, which is irreducible.

The proof uses of perversity only that the cohomology sheaves outside degrees `-1` and `0`
vanish and that `𝓗⁰` has finite support.
