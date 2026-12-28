# The diagonal of the dual plus centers

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.1, identifies the diagonal of plus centers as dual to the sum in Theorem 3.8.1. This module gives the calculation in the character model `ReductiveDualPlus` of the local pairing. It works for a general finite central pair $Z\to G$ with $\bar G=G/Z$.

`plusProjection` takes the completed character module back along the comparison of algebraic fundamental groups, then passes from the decomposition subgroup relations to the full augmentation relations. `plusProjection_mk` sends the class of a transported $y\in\pi_1(\bar G)$ to the class of $y$ in $\pi_1(\bar G)/I\pi_1(G)$. This proves surjectivity. Restricting characters along the projection gives `diagonalPlus` at each place. It is injective on complex points and sends elements in the same component to elements in the same component since the projection carries torsion to torsion.

`reductiveSum_val` calculates the underlying class of the sum over any finite set containing the support by applying `PlaceSystem.sumMap_eq` after reversing the completion comparisons. For a global character $s$ and a family $x$ in the direct sum of the local norm groups, `diagonalPlus_product` then gives

$$
\prod_v s_v(x_v)=s\bigl(\textstyle\sum_v x_v\bigr).
$$

Each local norm group is used through its inclusion in the corresponding character module. The proof bounds the product support by the finite support of $x$, then uses multiplicativity. `diagonalPlus_localizations` specializes this to the product one for a global divisor class by vanishing of its sum.
