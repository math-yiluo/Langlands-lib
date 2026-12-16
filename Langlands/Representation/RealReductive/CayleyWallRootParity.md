# Root parity for the coroot sign of a single Cayley wall

For a real Cartan root triple $C$ let $H$ be its real coroot. Define
`negativeCorootRoots` to consist of the roots $\gamma$ of the initial
Cartan with $\exp(\pi i\gamma(H))=-1$. If their number is $m$, define
`corootParitySign` to be $-(-1)^{\lfloor m/4\rfloor}$. These quantities
use no choice of positive system or discrete-series parameter. The
exponential in the definition is motivated by `corootSign_eq_complexExp`.

## Calculation on the compact Cartan

Let $b$ be a compact Cartan root with coroot generator $N$. Suppose $S$
is the common part of the adjacent positive systems obtained by adjoining
$b$ and $-b$. The reflection in $b$ permutes $S$ by
`compactCartanReflectWeight_mem_wall` and negates evaluation at $N$.
Thus $\sum_{\gamma\in S}\gamma(N)=0$ and $\rho(S\cup\{b\})(N)=i$.
For $\lambda(N)=0$ the definition of `wallResidualWeight` now gives

$$\exp W(\pi N)=-\prod_{\gamma\in U}\exp\gamma(\pi N),$$

where $U$ consists of the forms in $S$ with positive coroot evaluation.
Under the inner type hypothesis each factor squares to one by the full
coroot period. The product with its leading minus sign is therefore
$-(-1)^r$ where $r$ counts the negative factors.

The orthogonal roots give value one. Reflection bijects the negative
factors with the negative roots in $S$ having negative coroot evaluation,
so there are $2r$ roots giving value minus one in $S$. Here $b$ itself
gives value one. Negating roots doubles the count once more to $4r$.
`ncard_negative_coroot_roots` proves this cardinality by two disjoint
unions.

## Return to the initial Cartan

For $b$ the inverse Cayley root, `splitWallParameter_coroot` transforms
$\gamma(\pi N)$ into $\pi i$ times evaluation on $H$.
`ncard_negativeCorootRoots` uses the inverse maps on roots to transport
the count. For an inner type group with compact inverse Cartan, a form
vanishing on $N$ and singular only at the distinguished pair gives both
adjacent chambers. `coroot_parity_of_single_pair` proves $4\mid m$ and
equality of the residual sign with `corootParitySign`.

In the connected case `hasOnePairWallSeries_of_corootParity` substitutes
this expression in `hasOnePairWallSeries_of_wallParameterLift`. It still
assumes a single singular pair on the lift, and tests the scalar on one
nonzero vector of the original inducing series.
