# Descent of the alternating trace to spherical level

`cellAlternatingTrace_descent` is a consequence of finite trace interpolation
and exactness of compact open invariants. It handles a finite family of
admissible smooth representations $Y_i$ over a characteristic-zero field $k$
with an embedding into $\mathbb C$. Each carries a commuting group action.
Write $\Delta_U(g)$ for the [alternating trace difference](RegularCellTraceDifference.md)
with commuting element $\gamma$, multiplier $n$ and local test $f$ at $p$.

Suppose the adelic group splits by $e$ as $G\times H$ with
$G=\mathrm{GL}_{r+1}(L)$ over a $q$-adic field. The image of the local
group at $p$ has trivial projection to $G$. Write $K_0$ for the spherical
subgroup of $G$ and $I$ for the subgroup with diagonal reduction. The
levels $U,U'$ have images $K_0\times R,I\times R$ and admit splittings
at $p$ with the same local subgroup. For a label $g$ with $e(g)=(x,y)$ and
$x\in K_0$, put

$$
 b_d=e^{-1}(t_d,y),\qquad t_d=\operatorname{diag}(v^{d_i}),
$$

where $v$ has order one and $d$ ranges over strictly decreasing integer
tuples. Vanishing of $\Delta_{U'}(b_d)$ for every $d$ implies vanishing of
$\Delta_U(g)$.

## Proof

Extend each $Y_i$ to $\mathbb C$. Admissibility persists under this
extension, and `cellAlternatingTrace_scalar` identifies both alternating
differences with the images of the original differences. It suffices to
prove vanishing over $\mathbb C$ by injectivity of the field homomorphism.

1. For each degree apply [`exists_regularCellAwayTrace`](RegularCellAwayTrace.md)
   at the fixed coordinate $y$. It supplies an admissible $G$-representation
   $V_i$ and an intertwiner $u_i$ independent of the level in $G$. Since
   $x\in K_0$, `regularCell_trace_of_mem` identifies the degreewise difference
   at $U,g$ with $\operatorname{tr}((u_i)_{K_0})$. At $U',b_d$ the same
   construction gives $\operatorname{tr}(D_I(t_d)\circ (u_i)_I)$, where
   $D_I(t_d)$ is the sum indexed by $I/(I\cap t_d I t_d^{-1})$.
2. The singleton-block congruence subgroup lies in $K_0$. Apply
   [`equivariantFixedTrace`](EquivariantFixedTraceProof.md) at this inclusion
   to all $(V_i,u_i)$ together. It produces a finite set of irreducible
   admissible objects on which a dimension identity suffices. Apply
   [`exists_regularCellTrace`](RegularCellTrace.md) to this set. Its one
   family of coefficients $a_d$ recovers the spherical dimension on each
   object, including zero on nonspherical objects with nonzero $I$-invariants.
   The transfer gives

   $$\operatorname{tr}((u_i)_{K_0})=
     \sum_{d\in\operatorname{supp}a}a_d\operatorname{tr}(D_I(t_d)\circ(u_i)_I)$$

   in every degree. This step accounts for additional constituents at the
   refined level and requires no semisimplicity of $u_i$.
3. Multiply by $(-1)^i$ and interchange the finite sums. The result is
   $\Delta_U(g)=\sum_d a_d\Delta_{U'}(b_d)$ over $\mathbb C$, which vanishes
   by hypothesis. Only alternating vanishing was assumed. The coefficients
   can depend on the representations, labels and comparison operators.

Both trace identities use raw double-coset operators. In particular the
operator of $x$ at $K_0$ is the identity, with no index of $I$ in $K_0$.
