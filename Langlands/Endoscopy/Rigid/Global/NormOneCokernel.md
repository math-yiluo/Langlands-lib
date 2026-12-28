# Norm-one representatives for the degree-one cokernel

Let $X\subset Y$ be the relation and permutation lattices at a level $i$,
let $E$ be a finite Galois splitting field as in `FiniteClassCriterion`,
and let $J_E$ and $C_E$ denote its idèles and idèle classes. Write $|\cdot|$
for the normalized idelic norm. This is a reduction of the finite-level
cokernel in Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.5, to the norm-one groups.

`exists_normOne_ideleC` proves that each cokernel class has an equivariant
representative $p:X\to J_E$ with $|p(x)|=1$ for all $x$. Further,
`normOne_of_extension` shows that if the class map of such a $p$ extends
equivariantly to $Y\to C_E$, the extension necessarily takes norm-one values.

## Proof

Put $n=|M_i|$. Since $Y/X$ is the finite character module $M_i$,
`timesCard` is the equivariant map $Y\to X$ sending $y$ to $ny$.
For any representative $p$ from `ideleC_surjective`, define
$$
 f(y)=|p(ny)|^{1/n}.
$$
Positive real roots are multiplicative, and the norm is Galois invariant.
Thus $f$ is invariant and restricts to $|p|$ on $X$.

To obtain an invariant multiplicative section $s$ of the norm, put
$d=[E:\mathbb Q]$ and $r=|\operatorname{Gal}(E/F)|$. Take the positive
scalar idèle of $t^{1/(dr)}$ and multiply all its Galois conjugates.
The norm of a scalar idèle is its scalar to the $d$th power, so the
product has norm $t$. Its invariance follows by reindexing the product.

The restriction of $s\circ f$ to $X$ represents the trivial cokernel class
by `ideleC_eq_one_iff`, since the corresponding idèle-class map extends
across $Y$. Dividing $p$ by this restriction gives the desired norm-one
representative. Finally, an extension of its class map to $Y$ has norm one
on every $ny$, hence also on every $y$ by uniqueness of positive roots.
