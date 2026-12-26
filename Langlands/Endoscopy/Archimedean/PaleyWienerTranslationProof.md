# Proof of continuity under bounded affine changes

`PW.paleyWienerTranslation` proves `PW.PaleyWienerTranslationStatement`
using the seminorms of Mœglin–Waldspurger IV.1.3, p. 430.

For a target index $j$ put $i=i(j)$ and $u=u_j$. The triangle inequality
and the isometry property give
$$
\|w\|=\|u(w)-u(0)\|\le \|u(w)\|+\|u(0)\|.
$$
Adding the size terms and using the common bound $K$ gives
$$
1+d_Q(j)+\|w\|\le (1+K)(1+d_P(i)+\|u(w)\|).
$$
The real-part norms agree, so the exponential factors in the two
weights coincide. Raising the polynomial inequality to the power $N$
proves the weight bound. The affine maps are complex differentiable,
so the pullback preserves entire slices. This proves `AffineChange.full`.

Taking the supremum over all points bounds the degree $N$ seminorm of
the pullback by $(1+K)^N$ times the corresponding seminorm of the
input. Thus the linear pullback is continuous at every radius. Its
composite with each inclusion into the inductive limit factors through
the corresponding continuous map at that radius and the target
inclusion. The universal property of the locally convex inductive limit
then gives continuity on the whole space.

For each source index take the unique target index above it and the
inverse affine isometry on that slice. The inverse preserves the same
real-part norm, and $\|u^{-1}(0)\|=\|u(0)\|$ by isometry. The absolute
size difference is symmetric. This gives an inverse pullback with the
same bound. Its composition with the original pullback is the identity
on unrestricted families. Surjectivity of the inverse index map and of
each inverse isometry makes the inverse pullback injective, proving
the other composition identity. The resulting two continuous linear
maps on the inductive limits give the required homeomorphism.
