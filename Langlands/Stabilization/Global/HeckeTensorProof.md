# Proof of the trace products on the fixed space of the outside group

`heckeTensor` proves [HeckeTensorStatement](HeckeTensor.md). The statement
is an analytic step in the proof of Proposition 3.5.1 of Arthur, *The
Endoscopic Classification of Representations*, §3.5, pp. 161–162, around
(3.5.9)–(3.5.11). Two results enter only as hypotheses of the statement. The
first is `OperatorTraceBasisStatement`, which says that the diagonal of a
trace-class operator is absolutely summable in every Hilbert basis and that
`operatorTrace` equals the diagonal sum `traceIn` in that basis. It is used
for the global space and for each local space. The second is
`OperatorTraceLinearityStatement`, of which only `operatorTrace 0 = 0` is used.

Let $R$ be a `TestAction` on $H$ with Haar measure $\mu$, let $U\subseteq H$,
and let $f$ be a test with $f(gx)=f(x)$ for $g\in U$ (`Invariant`). Write
$R(f)$ for `R.act f`, so that $R(f)a=\int f(x)\,R(x)a\,d\mu(x)$ by the field
`integrated`.

## Fixed vectors

The lemma `TestAction.fixed_act_of_invariant` proves that $R(f)a$ is fixed by
$R(g)$ for $g\in U$. The bounded operator $R(g)$ commutes with the Bochner
integral of the integrable function $x\mapsto f(x)R(x)a$
(`ContinuousLinearMap.integral_comp_comm`), and $R(g)R(x)=R(gx)$. So
$$R(g)R(f)a=\int F(gx)\,d\mu(x),\qquad F(y)=f(g^{-1}y)\,R(y)a .$$
Left invariance of the Haar measure (`integral_mul_left_eq_self`) removes the
translation. Invariance of $f$ at the point $g^{-1}y$ gives
$f(g^{-1}y)=f(y)$, so the integral is $R(f)a$. The left translation is
measurable because $H$ is a topological group with Borel $\sigma$-algebra.

If $0$ is the only fixed vector, every $R(f)a$ is zero. So $R(f)=0$, and its
trace is $\operatorname{tr}0=0$ by the linearity statement.

## Integrated diagonal entries

The lemma `TestAction.inner_act_eq_integral` gives
$\langle a,R(f)c\rangle=\int f(x)\langle a,R(x)c\rangle\,d\mu(x)$: the inner
product with $a$ passes through the integral (`integral_inner`), and the inner
product is linear in its second argument.

Let $C$ be a `ProductBasis` with outside unit $u$, map $p$, Haar scalar
$c>0$, local actions $P_v$ with Hilbert bases $(e_{v,k})$, and global basis
vectors $e_i$ for tuples $i=(i_v)_v$. Assume
$f(x)=b\,\bigl(\prod_v g_v(p_v(x))\bigr)\,u(x)$. The lemma
`TestAction.ProductBasis.inner_act_inl` computes $\langle e_i,R(f)e_i\rangle$.
Put
$$\varphi_v(w)=g_v(w)\,\langle e_{v,i_v},P_v(w)e_{v,i_v}\rangle,\qquad
\Phi(y)=\prod_v\varphi_v(y_v).$$
Each $\varphi_v$ is integrable for the local Haar measure $\nu_v$, because
$w\mapsto g_v(w)P_v(w)e_{v,i_v}$ is integrable (the field `integrable` of
$P_v$) and so is its inner product with a fixed vector
(`Integrable.const_inner`). Since the local measures are $\sigma$-finite,
$\Phi$ is integrable for $\prod_v\nu_v$ (`Integrable.fintype_prod_dep`).

At a point $x$ of the support of $u$ the field `tensor` gives
$u(x)\langle e_i,R(x)e_i\rangle=\prod_v\langle e_{v,i_v},P_v(p_v(x))e_{v,i_v}\rangle$.
Hence $f(x)\langle e_i,R(x)e_i\rangle=b\,\Phi(p(x))$ there. Off the support
$u(x)=0$, so $f(x)=0$ and the integrand vanishes. The integrand is therefore the
indicator of the support of $u$ times $b\,\Phi\circ p$. The support is
measurable (the field `support`), so the integral becomes the integral of
$b\,\Phi\circ p$ against the restriction of $\mu$ to the support
(`integral_indicator`). The field `measure` says that $p$ carries this
restriction to $c\prod_v\nu_v$. Since $\Phi$ is integrable for $\prod_v\nu_v$, it is a.e. strongly
measurable for this image measure, and `integral_map` changes variables. Then
`integral_smul_measure` takes out the factor $c$, and Fubini for finite
products (`integral_fintype_prod_eq_prod`) gives $\prod_v\int\varphi_v\,d\nu_v$.
By `inner_act_eq_integral` for $P_v$ each factor is
$\langle e_{v,i_v},P_v(g_v)e_{v,i_v}\rangle$, so
$$\langle e_i,R(f)e_i\rangle=b\,c\prod_v\langle e_{v,i_v},P_v(g_v)e_{v,i_v}\rangle .$$

For a basis vector of the second part, $R(f)e$ is fixed by the first
section. The field `complement` makes it orthogonal to that basis vector.
This is `TestAction.ProductBasis.inner_act_inr`.

## The trace

The lemma `TestAction.ProductBasis.operatorTrace_act` proves
$\operatorname{tr}R(f)=b\,c\prod_v\operatorname{tr}P_v(g_v)$. Since $R(f)$ is
trace class (the field `traceClass`), the global basis statement gives
$\operatorname{tr}R(f)=\sum_k\langle e_k,R(f)e_k\rangle$ over the index type
of the global basis, with absolutely summable terms. The terms of the
second part vanish, so the sum is the sum over the tuples $i$
(`Function.Injective.tsum_eq` for the left inclusion). By the diagonal formula
it equals $b\,c\sum_i\prod_v d_v(i_v)$, where
$d_v(k)=\langle e_{v,k},P_v(g_v)e_{v,k}\rangle$.

If $b=0$ both sides are $0$. Otherwise $bc\neq0$. Dividing the absolutely
summable global diagonal by $bc$ shows that $i\mapsto\prod_v d_v(i_v)$ is
summable. The local basis statement, applied to the trace-class operators
$P_v(g_v)$, shows that $d_v$ is absolutely summable with sum
$\operatorname{tr}P_v(g_v)$.

The lemma `HeckeTensor.tsum_pi_prod` concludes. Let $d_v$ have sums $T_v$
and let the product family be summable. For finite sets $s_v$ of local
indices, the sum of the product family over the box $\prod_v s_v$
(`Fintype.piFinset`) is $\prod_v\sum_{k\in s_v}d_v(k)$ (`Finset.prod_univ_sum`).
The boxes are cofinal among the finite sets of tuples, since a finite set of
tuples lies in the box of its coordinate images. So these box sums converge to
$\sum_i\prod_v d_v(i_v)$. On the other hand each coordinate $s\mapsto s_v$
tends to infinity, so the finite product of the local partial sums converges
to $\prod_vT_v$ (`tendsto_finsetProd`). Limits in $\mathbb C$ are unique,
so $\sum_i\prod_v d_v(i_v)=\prod_v\operatorname{tr}P_v(g_v)$.

The four lemmas together give the three assertions of `HeckeTensorStatement`.
