# Kernels of matrices over power series acting on jets

`Langlands.AffineJet.jetKernel` proves `JetKernelStatement` from
`Langlands.Algebra.AffineJet.PolynomialLifting`. Write $R=k[[X]]$ for the
power series ring over a field $k$, and $L=R^J$ for a finite index type $J$.
The field and index type can lie in independent universes. For a square
matrix $A$ over $R$ with $\operatorname{ord}(\det A)=d\le N$ finite, the
induced map $A_N$ on $N$-jets satisfies

$$
\dim_k\ker A_N=d,\qquad \ker A_N\subseteq X^{N-d}L/X^NL.
$$

These are the dimension and containment assertions of Goresky, Kottwitz
and MacPherson, *Codimensions of root valuation strata*, arXiv math/0601197v1,
§10.2, Lemma 10.2.2, pp. 20–21 (source `gkm-root-valuation-strata-math-0601197v1`,
SHA-256 `6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`).
Here $X$ plays the role of $\epsilon$ in the paper. The further identification
with $\ker A_d$ lies outside `JetKernelStatement`.

## Truncation and the adjugate

The auxiliary results are in `Langlands.AffineJet.JetKernel`.
`coeffsBelow m` reads the coefficients of degrees below $m$ in one series.
It is surjective by zero extension, and its kernel is the ideal $(X^m)$
viewed as a $k$-subspace. Applying this criterion to each coordinate gives
`truncate_eq_zero_iff`. Subtraction gives `truncate_eq_iff`, which expresses
equality of jets as congruence modulo $X^N$. The linear map `truncateLin N`
is surjective because `lift` is a section. Equality of jets persists under
projection (`truncate_mono`) and preserves membership in a set admissible
at that level (`mem_of_admissible`).

Matrix multiplication preserves coordinatewise divisibility by $X^N$
(`mulVec_dvd`). In particular, replacing an arc by the zero extension of its
jet leaves the jet of its image unchanged. Thus `jetLinearMap_truncate`
identifies `jetLinearMap N A` with $A_N$, and `mem_ker_jetLinearMap_iff`
tests membership in its kernel on any representative.

Write $\det A=X^d u$. The coefficient of degree $d$ in $\det A$ is nonzero,
so $u$ is a unit. In `exists_mul_eq_X_pow`, the two adjugate identities give
$AB=BA=X^d I$ for $B=u^{-1}\operatorname{adj}(A)$. If $v=X^{d+K}w$, then
$h=X^K B w$ satisfies $Ah=v$ (`exists_mulVec_eq`). In particular
$X^NL\subseteq X^dL\subseteq AL$, using $d\le N$ and $K=0$.

## Dimension via the two cokernels

In `finrank_ker_jetLinearMap`, compose truncation with the quotient map to
$\operatorname{coker} A_N$. This surjection from $L$ kills $AL$ by
`jetLinearMap_truncate`. Conversely, if the jet of $m$ is $A_N z$, then
$m-A(\operatorname{lift} z)\in X^NL\subseteq AL$, so $m\in AL$. The first
isomorphism theorem and rank–nullity for the finite-dimensional endomorphism
$A_N$ now give

$$
\dim_k\ker A_N=\dim_k\operatorname{coker} A_N=\dim_k(L/AL).
$$

`finrank_quotient_range_toLin'` computes the last dimension by Smith normal
form. Since $\det A\ne 0$, multiplication by $A$ identifies $L$ with the
full-rank submodule $AL$. The Smith bases of $L$ and $AL$ have the form
$b_i$ and $a_i b_i$ with $a_i\ne 0$. Sending $b_i$ to $a_i b_i$ and then
including $AL$ into $L$ gives a diagonal endomorphism of determinant
$\prod_i a_i$. The two identifications of $L$ with $AL$ give associated
determinants by `LinearMap.associated_det_comp_equiv`. Units have order zero,
so `PowerSeries.order_prod` yields $\operatorname{ord}(\det A)=\sum_i
\operatorname{ord}(a_i)$.

For each nonzero $a$ of order $m$, factoring off its unit part gives
$(a)=(X^m)$. The map `coeffsBelow m` induces $R/(a)\cong k^m$, proving
finiteness and dimension $m$ in `finrank_quotient_span_singleton`.
`Submodule.finrank_quotient_eq_sum` adds these dimensions for the $a_i$,
giving $\dim_k(L/AL)=d$.

## Containment

For $z\in\ker A_N$, put $x=\operatorname{lift} z$. In `jetKernel_containment`,
$Ax\in X^NL$ implies $X^dx=BAx\in X^NL$. Cancelling the nonzero factor
$X^d$ gives $x\in X^{N-d}L$. Reading the coefficients of $x$ in degrees
$r<N-d$ gives precisely the claimed vanishing of $z(j,r)$.
