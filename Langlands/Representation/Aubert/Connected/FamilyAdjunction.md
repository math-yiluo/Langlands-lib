# Adjunctions for the sum of inductions

The construction implements the finite product of Levi categories used in the fixed-support argument of Cheng–Kaletha, arXiv:2607.10660v1, proof of Proposition 3.8.3, pp. 42–43. The categorical formulas follow from the universal properties of finite biproducts.

For categories $B_j$ indexed by a finite type and functors $I_j:B_j\to C$, `sumFunctor` sends a tuple $Y$ to $\bigoplus_j I_jY_j$. It acts by the biproduct map of the component morphisms. Write $R$ for a tuple of functors $R_j:C\to B_j$.

* For $I_j\dashv R_j$, `sumLeft` restricts a map out of the sum to each summand, then applies the component adjunction. The inverse uses the coproduct map. The counit on summand $j$ is the component counit. The $j$th unit is the component unit followed by $R_j$ of the inclusion.
* For $R_j\dashv I_j$, `sumRight` transposes a tuple of maps and uses the product map into the sum. Its inverse uses the projections and inverse transpositions.

Naturality follows from the map formulas for the biproduct and the naturality of the hom-set equivalences. Both constructions also work for the empty family.

At support size $t$, use `LeviFamily` and `Rank` from `Connected.Parabolic`. The individual `second` and `oppositeSecond` restrict the two finite-length adjunctions from `Connected.FiniteAdjunction`. The product adjunctions, with the left adjoint written first, are

| Adjunction | Left | Right |
| --- | --- | --- |
| `frobeniusSum` | `jacquetFamily` | `inductionSum` |
| `oppositeFrobeniusSum` | `oppositeJacquetFamily` | `oppositeInductionSum` |
| `secondSum` | `inductionSum` | `oppositeJacquetFamily` |
| `oppositeSecondSum` | `oppositeInductionSum` | `jacquetFamily` |

In particular each of the four functors is both a left and a right adjoint, and hence preserves finite colimits and finite limits. This also proves exactness in the same sense for the component functors and for the corresponding functors on all finite-length objects. The module registers both adjoint instances at each level. Detection of zero objects is a separate issue for the family.
