# From complex polynomial lifts to real charts

The proof of `weylDiscriminantComplexCharts` uses the Haar measure estimate
`productExponentialHaarBound` on the norm-one group with the given basis.
The source map is the translated product of exponentials. Its measure
constant is independent of the translating element.

For the target, take the projections $Q_j$ from
`complexCoordinateNormalization` with constant $J$. Enlarge the polynomial
map to $y\mapsto(p(y),0)$ with values in $F\times\mathbb R^m$. At length
bound $n+1$ use the linear maps and target values
$$
 L_{ij}(v,w)=(U_i v,Q_j q_i v),\qquad z_{ij}(t)=(0,t).
$$
Given a lift $u$ for index $i$, apply normalization to $q_i p u(0)$ and
$T=q_i\,dp_{u(0)}\,du_0$. This gives an index $j$ for which
$\psi=Q_j q_i p u$ takes zero into the open unit ball. The chain rule
gives $d\psi_0=Q_jT$. The determinant inequality from normalization and
the scaled bound for the lift cancel the positive factor $\prod_l s_l$.
If there are $r$ original indices, the polynomial bound with coefficient
$rJ+CJ$ and exponent $b+m$ suffices for both the number of pairs and the
factor in the resulting Jacobian bound.

Since $\Xi_d(x)>0$, this bound implies that $d\psi_0$ is injective. For a
vector $v$ annihilated by $U_i\,dp_{u(0)}$, the tangent condition gives
$v=du_0(w)$. If $Q_j q_i\,dp_{u(0)}$ also kills $v$, then $d\psi_0(w)=0$
and hence $v=0$. Thus the projected differential is injective at the base
point. Polynomiality gives continuous differentiability of $p$ by testing
in basis coordinates. Openness of injectivity in finite dimension and
continuity of the lift at zero give the required injectivity nearby.
The local equations for $u$ then give the fibre condition with $y=u(t)$.
