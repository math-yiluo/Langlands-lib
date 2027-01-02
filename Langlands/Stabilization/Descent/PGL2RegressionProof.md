# The unique component multiplier for the projective involution

`pgl2Regression` proves `PGL2RegressionStatement` from the four hypotheses
in [the statement](PGL2Regression.md). It evaluates the expressions there
on the same test and measures. Write $J$ for `orbital h m`. The rational
and scalar calculations both give $J$, while the common factor in the two
downstairs expressions is $2J$. Since $J>0$, the required multiplier is
$1/2$.

## Three counts

`PGL2InvolutionStatement` over $\mathbb Q$ gives the rational component
count directly. Its scalar conjugacy criterion also gives `signs_card`.
Indeed, `atField` over $\mathbb Q$ acts as the identity, so the scalars
whose lifts are conjugate to $M$ form the two-element set $\{1,-1\}$.

Over $L=\overline{\mathbb Q}$ the same hypothesis gives two geometric
components. To count `FixedCosets`, the proof verifies the fixedness
condition for every representative $g$ of every component. Entrywise
Galois action fixes $M$, so it preserves the commutation relation with $M$
and hence the projective image $T$ of the commutant. It also fixes the
projective reflection $d$ represented by $\operatorname{diag}(1,-1)$.
Either $g$ or $gd$ belongs to $T$. In the second case use
$$
(gd)\sigma(gd)^{-1}=gdd^{-1}\sigma(g)^{-1}=g\sigma(g)^{-1}.
$$
Thus $g\sigma(g)^{-1}\in T$ in both cases, and the subtype of fixed
components is equivalent to the whole coset space.

## Heights and volumes

`GeneralLinearGroup.det_scalar` gives $\det(cI_2)=c^2$. Taking absolute
values and applying `Real.log_pow` gives $\log|c^2|=2\log|c|$. For any
$d>0$, the same integer $n$ witnesses $n=dx$ and $nd^{-1}=x$.
Consequently the pullback of $\mathbb Z$ under multiplication by $d$ is
$d^{-1}\mathbb Z$. The interval $(0,d^{-1}]$ is a fundamental domain by
`isAddFundamentalDomain_Ioc` and has Lebesgue measure $d^{-1}$.

`centres_nonempty` takes the four character models from
`PGL2TamagawaStatement` and obtains their open kernels from its numerical
clauses. Applying those clauses to any `Centres` gives $\tau(G)=\tau(T)=2$
and Tamagawa number one for each induced character model. The scalar and
matrix groups use the same trivial character action. Dividing by the
height volumes for exponents $1,2,2$ gives `volScalar`, `volGL` and
`volUpstairs` equal to $1,2,2$, respectively.

## Limit and comparison

In each local field the condition $x^2+1\ne0$ holds on an open
neighbourhood of zero. Imposing it leaves the punctured neighbourhood
filter unchanged, and this filter is nontrivial in a nontrivially normed
field. The real coordinate and the product over the finite places combine
by `nhdsWithin_prod_eq` and `nhdsWithin_pi_neBot`. This proves
nontriviality even with every coordinate required to be nonzero.

For $2\in S$, `PGL2ProductStatement` supplies compatible measures and, for
every such choice, positivity of $J$, `unfolded h m` equal to $J$ and
convergence of `regular h m` to $J$ at zero. Restricting this convergence
to `punctured S` gives `atIdentity h m` equal to $J$ by `Tendsto.limUnder_eq`.
Applying `PGL2ScalarStatement` to the involution hypothesis also gives
`fibreIntegral h m` equal to half the unfolded integral.

Substitution in the definitions now gives the following values.

| Expression | Substitution | Value |
| --- | --- | --- |
| `rationalValue` | $2^{-1}(2J)$ | $J$ |
| `viaFibre` | $1^{-1}(2(J/2))$ | $J$ |
| `common` | $2\cdot 2^{-1}(2J)$ | $2J$ |
| `page789` | $2(2J)$ | $4J$ |
| `page828` | $1^{-1}\cdot 2^{-1}\cdot 2\cdot 2^{-1}(2J)$ | $J$ |
| `page830` | $2^{-1}(2J)$ | $J$ |

In `page828` the reciprocal sign count acts on the expression using the
full unfolded integral. In `viaFibre` the division by two already occurs
in the fibre integral. Finally, cancelling the nonzero $J$ rules out
$4J=J$ and turns $b(2J)=J$ into $2b=1$. This proves the equivalence with
$b=2^{-1}$ for every real $b$ in this example.
