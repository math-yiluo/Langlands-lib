# Regular unitary base change from relative similitudes

`UnitaryRegularFundamentalLemmaOfCore` states that the relative spherical and
unit fundamental lemmas imply `UnitaryRegularSphericalFundamentalLemma` and
`UnitaryRegularUnitFundamentalLemma`. The two hypotheses range over
characteristic-zero nonarchimedean local fields and positive matrix
sizes. The conclusion uses the rank range of the unitary statements
at standard antidiagonal charts for rational primes \(p\) unramified
in the CM field \(K\).

Under the same unramified-prime hypothesis, write \(F_v\) for the
completion of the totally real field at \(v\mid p\) and \(M_v\) for
the product of CM completions above \(v\). This is an unramified
quadratic étale \(F_v\)-algebra, split when \(v\) splits in \(K\).
In the unitary specialization the relative scalar extension is \(L_v=M_v\),
and the constraint on both groups is multiplier one.
`UnitaryCMChartComparison` gives the relative data at the \(F_v\), the
ordinary and extension group equivalences, and the agreement of the
regular stable and norm relations. The identification of \(L_v\) with the
coefficient algebra intertwines its generator with CM conjugation. The
place labels intertwine the permutation of the coefficient fields with
`placeConj`, so at a split place the generator exchanges the two components.
On the upper multiplier-one group the action intertwines with `chartTwist`,
the inverse of the transported matrix involution. The comparisons use the
published level groups and norms.

| Chart object | Ambient object | Comparison statement |
| --- | --- | --- |
| `UnitaryPoints`, `unitaryLevel` | Product of the base relative similitude groups and their levels | Ordinary multiplier-one identification in `UnitaryCMChartComparison` |
| `LinearPoints`, `linearLevel`, `chartTwist` | Relative groups over the CM algebras with the cyclic action | Extension multiplier-one identification and action in `UnitaryCMChartComparison` |
| Regular stable and twisted norm fibres | Component separability and the relative stable and norm conditions | Fibre equivalences in `UnitaryCMChartComparison` |
| Spherical norm pairs and regular orbital sums | Constrained Satake transforms and regular product orbital integrals | Compare the normalized Satake transforms on the lattice of multiplier valuation zero. Disintegrate the ambient orbital quotients using the associated chart centralizer Haar measures. |
| Spherical and unit matching | Regular matching in the relative similitude groups | `UnitaryRegularFundamentalLemmaOfCore` |

The reduction uses the subgroup comparison for Hecke functions, stable
classes and quotient measures in Clozel, *The fundamental lemma for
stable base change*, §6.1, printed pp. 282–285, with the spherical
statement in Theorem 1.1, printed p. 256. The scalar-algebra and twist
identifications specialize this comparison to quadratic unitary base change.
[Clozel 1990](https://doi.org/10.1215/S0012-7094-90-06112-5)

The unit statement uses Kottwitz, *Base change for unit elements of Hecke
algebras*, printed pp. 237–239 and 243–244, with the central quotient
comparison in §4, printed pp. 249–250.
[Kottwitz 1986](https://www.numdam.org/item/CM_1986__60_2_237_0/)
