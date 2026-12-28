# Changing the compact subgroup in a centralizer mass

The abstract group $T$ here models the degree-zero part of an adelic torus.
`CentralizerQuotient` specifies subgroups $R,K$ modelling its rational and
compact subgroups, and a nonempty finite multiplicity set $B$ for the kernel
on coinvariants. The only finiteness hypotheses on the subgroups are that
$T/(RK)$ and $R\cap K$ are finite. The scalar `factor` is

$$
 c=|B|\frac{[T:RK]}{|R\cap K|}.
$$

This is the class number expression with volume one assigned to $K$.
The calculation is purely group theoretic and takes the data as given.

For $L\le K$ of finite index, `refined_finite` and `refined_factor` show
that $T/(RL)$ and $R\cap L$ are finite and

$$
 |B|\frac{[T:RL]}{|R\cap L|}=c[K:L].
$$

Indeed $[RK:RL]=[K:L(R\cap K)]$ by the modular law. The other factor in
$[K:L]$ is $[R\cap K:R\cap L]$. Multiplying out gives `index_balance`.
The latter is a natural number identity using the convention that infinite
indices and infinite cardinalities map to zero. Since $R\cap L$ is a subgroup
of the finite group $R\cap K$, its cardinality is positive. The identity
therefore forces $[T:RL]$ to be nonzero as well, and division is legitimate.
