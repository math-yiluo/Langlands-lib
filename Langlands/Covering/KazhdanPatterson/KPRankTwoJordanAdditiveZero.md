# Additive cancellation in one adèlic coordinate

`jordanInsert` embeds the completion at an infinite place $w$ additively in the adèles, setting every other component to zero. Write $J$ for this map and $P$ for projection to $w$.

For an integrable complex function $f$ on the adèles, `integral_eq_zero_of_jordanInsert` deduces vanishing of the integral from vanishing of all local integrals of $z\mapsto f(x+Jz)$. Both additive Haar measures may be normalized arbitrarily. Multiply $f(x)$ by the indicator of the local open unit ball at $z$. The product integral is the original integral times a finite, strictly positive volume. The two changes of variable
$$
  (x,z)\longmapsto(x+Jz,z)\longmapsto(x+Jz,z-P(x+Jz))
$$
preserve product Haar measure by translation in each fibre. Since the last coordinate is $-P x$, Fubini now gives zero by the assumed cancellation.

`integral_eq_zero_of_jordanArchCancellation` applies this to each integrable parameter slice satisfying `JordanArchCancellation`. Replace the local component of $x$ by one and dilate it by $z$. This gives $x+J(z-P x)$, whose local integral equals that for $x+Jz$ by translation invariance.
