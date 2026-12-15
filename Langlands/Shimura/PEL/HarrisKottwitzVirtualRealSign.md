# Real signs in the diagonal comparison

`realEmbedding` extends a complex embedding to an algebra map on the real tensor algebra. For a regular elliptic rational element in a division algebra, write $M$ for the generated CM field. Fix a `RealHodgeFrame` with complex structure $J_H$ and let $J_P$ be the conjugated complex structure of a regular period frame. Let $B$ be the trace-basis average of its normalized Riemann form and $P$ the rational Hodge form.

Suppose $a$ is a unit with nonzero diagonal functional, $b$ is a virtual change, and $c\in M$ satisfies the row identity

$$B(1,cxb)=P(a,ax)\quad(x\in M).$$

Then `diagonal_sign` proves that CM conjugation fixes $c$ and that for every embedding $\tau:M\to\mathbb C$ there is $r>0$ with

$$\tau(cb)\,\tau_{\mathbb R}(J_H)=r\,\tau_{\mathbb R}(J_P).$$

Indeed, the adjoint of the action of $M$ on each form is complex conjugation. This upgrades the row identity to $B(x,cby)=P(ax,ay)$. The right side is alternating. By nonvanishing of the row and `averageTwist_fixed`, conjugation fixes $cb$, hence also $c$. The equality on both variables extends to the real tensor algebra. Multiplication by $a$ is invertible, so the positive Hodge inequality restricts to the twist on $M$. The normalized period inequality and `averageTwist_sign` then give the claimed comparison. This identifies the signs one embedding at a time.
