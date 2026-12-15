# Weyl normalization of split orbital integrals

Let $e$ identify a topological group $E$ with $\mathrm{GL}_2(F)$ over an `RCLike` field. Suppose $p^{-1}e(x)p=\operatorname{diag}(a,b)$ with distinct entries. Write $D$ for the Weyl discriminant and $d$ for the real dimension of the field. For any regular right invariant measure on the left centralizer quotient of $x$ and any additive Haar measure $dz$, `split_power_orbital` gives a common real scalar $c$ for all powers with $a^m\ne b^m$ and all continuous tests satisfying `SliceInvariant`. The identity is

$$\sqrt{\|D(e(x)^m)\|^d}\,O_x(g\mapsto f(e(g)^m))
= c \int_F f(\operatorname{triangle}(a^m,b^m,z))\,dz.$$

The orbital integral uses the quotient for $x$ throughout. The Bochner integrals are total, with no integrability assertion.

`splitScale` is $s=(a-b)/\sqrt{\|a\|\|b\|}$. Conjugating the diagonal by the upper shear of parameter $z$ gives the normalized triangular coordinate $s z$. By `weylDiscriminant_diagonalUnits` the norm of the discriminant is $\|s\|^2$. Both computations apply to the powered entries as well.

`SliceInvariant` permits unitary conjugation and replacement of the triangular parameter by any scalar of the same norm. The proof checks this symmetry for bi-unitary tests via `eq_profile`, and for `radialTransfer` and `halfTransfer` from their definitions. Unitary conjugation preserves the normalized excess by the trace of the Gram matrix. It also preserves the normalized trace.

These calculations give an internal application of `integral_splitQuotient`. The symmetry allows the real dilation $z\mapsto\|s\|z$ in place of $z\mapsto sz$. Its inverse Jacobian $\|s\|^{-d}$ cancels the displayed Weyl factor by the additive Haar scaling formula, leaving the original quotient constant independent of $m$.
