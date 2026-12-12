# A strict bound for scalar quotients of Jacquet modules

`Langlands.Jacquet.strict_bound_of_coinvariant_functional` derives a one-direction necessity estimate for square integrability from `measure_centralCell` and `weight_mul_enorm_sq_lt_one_of_memLp_cells`. It is used in the proof of the segment realization in Zou, Proposition 3.16.

Let $g$ be central in the Levi and weakly contracting at a compact open Iwahori subgroup $K$ with pairwise disjoint cells $K g^n K Z/Z$. Suppose a functional $f$ on ordinary coinvariants has eigenvalue $\mu$ under precomposition by $g$ and is nonzero on the image of a $K$-fixed vector $v$. Pull $f$ back along the quotient map after averaging over $K$. This gives a smooth dual vector even after twisting by a character $\chi$ trivial on $K$. By `mk_compressedAction_of_factor` its coefficient on $v$ at $g^n$ is $(\chi(g)\mu)^n f([v])$.

The cell volume is the volume of $KZ/Z$ times the $n$-th power of the contraction index $I$. Indeed the index is multiplicative along the powers by `iwahoriIndex_mul`. Square integrability of the twisted coefficient on these disjoint cells forces $I|\chi(g)\mu|^2<1$.
