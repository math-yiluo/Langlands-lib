# The difference of geometric class sums on a Levi

This is a regrouping argument for the central remainder in Mezo,
*Comparisons of general linear groups and their metaplectic coverings II*,
Lemma 11.1 and the proof of Theorem A(ii) on p. 571. It works separately on a
standard Levi $B$ of $\mathrm{GL}_r$ with $r>1$ under `KPMezoAssumptionOne`.
Write $[x]$ for the rational class in the Levi and $R(x)$ for the rational
lift of its image in the ambient group.

Let $D$ be `CoefficientDescent` data for the linear and covering coefficients
$a,b$ at a set of places $S$. `D.SmallerComparison` says that the two descended
coefficients agree on supported nonidentity unipotent orbits when the
coefficient centralizer algebra has dimension strictly less than $r^2$.
Assume this condition. Let $I$ be a class function and $W$ a `LeviOrbitalWeight`
on the cover. Assume both weighted class sums are summable and, at each primary
$x$ with $a([x])\ne 0$, assume

$$
\sum_{u\in \mu_n(K)^{\operatorname{length}(B)}} I([ux])= n W(R(x^n)).
$$

Here $ux$ denotes block scalar translation. `HasSplitMatch.sum_translates`
proves this hypothesis from the splitting of the two orbital weights at $x$ and
a choice of block. The block scalars decompose into a diagonal scalar and a
relative translation fixing that block. Each split term is invariant under the
diagonal subgroup of order $n$. The relative sum is the covering value.

For $P$ the distinct power classes of scalar translates of nonidentity
unipotents, take $x_i$ to be the primary preimage chosen by
`centralPowerIndex B n Set.univ` for $i\in P$. There is no restriction on the
scalar from the set of places. With $W_{\rm cl}$ the induced class value,
`D.class_difference` gives

$$
n\sum_t b(t) W_{\rm cl}(t)-\sum_t a(t) I(t)
= n\sum_{i\in P} (b(i)-a([x_i]))W(R(x_i^n)).
$$

To prove this, replace $b(i)$ on $P$ by $a([x_i])$ and leave $b$ unchanged
elsewhere. This auxiliary coefficient is supported on primary classes because
primarity passes to powers and respects rational conjugacy. On the power of
any primary $x$ the auxiliary value is $a([x])$. On $P$ this follows from
`linear_fiber`. Off $P$ the two support conditions agree. For supported
semisimple elements apply the quotient volume comparison. For a nonidentity
unipotent part the centralizer algebra must have smaller dimension, since a
single block with scalar semisimple part would already give a class in $P$.
Apply `SmallerComparison` after descent.

Now `hasSum_primaryLevi_of_power` groups the ordinary series by its powers.
The linear coefficient is constant under block translations, so orbital
matching gives the covering series with the auxiliary coefficient and the
factor $n$. Subtraction from the original covering series leaves a sum
supported on $P$, where `classValue_mk` evaluates the weight on $R(x_i^n)$.
The calculation does not require equality of the original coefficients on $P$.
