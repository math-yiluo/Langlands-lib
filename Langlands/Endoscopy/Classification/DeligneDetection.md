# Detecting trivial Deligne action from traces

A presentation of an Arthur parameter by blocks may specify only an identity of traces. For the co-tempered construction one needs to recognize triviality on the Deligne $\mathrm{SL}_2(\mathbb C)$ in each block, including after twisting. The motivation comes from the parameter decomposition, exchange of the two special linear groups and use of the twisted factors in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 20, 29, 102–103. The following numerical test is an internal construction for arbitrary complex matrix representations of this group.

## A nonnegative integer

Set $t=\mathrm{diag}(i,-i)$. Given a homomorphism $\rho$ into $\mathrm{GL}_n(\mathbb C)$ write $T$ for the linear map of $\rho(t)$ and put

$$A=\tfrac14(1+T+T^2+T^3),\qquad d(\rho)=\dim_{\mathbb C}\operatorname{im}(1-A).$$

These are `avg` and `defect`. The equality $t^4=1$ gives $TA=A$ by cycling the terms. Thus every power of $T$ fixes the image of $A$, giving $A^2=A$. Conversely $A$ fixes every vector fixed by $T$. The complementary idempotent has trace equal to its rank. Consequently `defect_trace` computes the integer in $\mathbb C$ as

$$d(\rho)=\chi_\rho(1)-\tfrac14\sum_{k=0}^3\chi_\rho(t^k).$$

## Vanishing and additivity

By the trace criterion for idempotents, vanishing is equivalent to $A=1$, hence to $T=1$. The matrix $t$ conjugates each elementary transvection of parameter $a$ to the one of parameter $-a$. If $\rho(t)=1$, the two images agree. Taking $a$ to be half of any given parameter shows that the transvection at the given parameter has trivial image. The transvection induction principle for $\mathrm{SL}_2$ gives triviality on the entire group. The converse follows by evaluating the trivial action at $t$. Together these implications give `defect_zero`.

`defect_sum` sums the four trace evaluations over a multiset of representations with varying dimensions. In `trivial_iff`, if the trace of $\rho$ is the sum of the traces in this multiset at every group element, injectivity of the natural number cast gives equality of the corresponding integers. Their sum vanishes precisely when each integer vanishes. Thus the whole action is trivial exactly when each block action is trivial. This uses no irreducibility, continuity or semisimplicity premise.
