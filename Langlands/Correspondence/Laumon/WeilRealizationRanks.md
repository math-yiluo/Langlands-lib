# Rank invariance under isomorphism of Weil realizations

Let `X` be separated and of finite type over a finite field `k`. Let `K` and `L` be
bounded constructible complexes with coefficients in `PadicAlgCl ℓ`, where `ℓ` is
prime and different from the characteristic of `k`. Suppose their Weil realizations
are isomorphic.

- `stalkRank_eq_of_weilRealization_iso` identifies the signed stalk ranks of `K`
  and `L` at every closed point of `X`.
- `genericRank_eq_of_weilRealization_iso` identifies their signed generic ranks
  when `X` is integral.

The ranks are the alternating sums in `EulerPoincare`. They use the generic and
geometric stalk dimensions in Laumon (2.2.1), p. 155. [EulerPoincare.md](EulerPoincare.md)

For the stalk ranks, the isomorphism of Weil realizations induces an isomorphism
on each cohomology sheaf. `stalkLinearEquivOfIso` gives a linear equivalence of
geometric stalks in each degree. The equality of ranks follows by summing their
dimensions with signs. [StalkDimensionBaseChange.md](StalkDimensionBaseChange.md)

For the generic ranks, constructibility and boundedness give a nonempty open
for each complex on which all its cohomology sheaves are lisse
(`exists_isAdicLisseSheaf_curveCohomologySheaf`). The two opens intersect because
`X` is integral. Their intersection contains a closed point
(`exists_finitePoint_mem`). For each complex, the lisse sheaves on its open have
equal dimensions at that closed point and at the generic point. The proof uses
`stalkDimension_eq_finrank_geometricStalkFunctor`, `genericStalk_finrank_eq` and
`finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf` for this comparison.
The signed stalk ranks at the chosen point therefore compute both signed generic
ranks. [LocalTermsBounds.md](LocalTermsBounds.md), [LisseStalkDimension.md](LisseStalkDimension.md)

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, (2.2.1), p. 155.
