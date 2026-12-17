# Order of the full discriminant on a root valuation stratum

`stratumDiscriminant` proves `StratumDiscriminantStatement` in the
normalization of [RootStratum](RootStratum.md). Let $\ell$ be the order
of $w$ and write $t=u^\ell$. The valuation $r(\alpha_i)$ of
Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
§8.1, pp. 17–18, corresponds to $m_i/\ell$. The proof works directly
with the integer orders $m_i$ in $u$.

Choose the Cartan lift $y$ witnessing membership of $a$ in the stratum.
By `SymmetricAlgebra.lift_ι_apply`, the coefficient of $u^j$ in the
value of `toralLinear k (P.root i)` under `toralArc y` is the evaluation
of `rootForm k P i` on $y_j$. Membership in `cartanStratum` says that
these coefficients vanish below $m_i$ and are nonzero at $m_i$.
Thus `PowerSeries.order_eq_nat` gives order $m_i$ for this factor.

Apply the lift's equality on invariant functions to the discriminant $D$.
By `rootDiscriminant_val`, the expansion of $D(a)$ is the product of the
series just computed, over **all** roots. By `PowerSeries.order_prod`
its order is the finite sum $\sum_i m_i$. If $D(a)$ were zero, its
expansion would have infinite order, a contradiction.

Since $\ell>0$, `PowerSeries.order_expand` computes the same order as
$\ell$ times the order in $t$. Applying `ENat.toNat` gives
$$
\ell\,\operatorname{ord}_t D(a) = \sum_i m_i,
$$
where the order on the left is `Local.discriminantOrder` for the
invariant arc. This calculation only uses the given lift and its
coefficient conditions, so it needs no further hypothesis on $\zeta$
or the characteristic.
