# Transport through a Harris isometry

`CrystalPeriod.PeriodIsometry` is a linear equivalence from $J\otimes_{\mathbf Q} A$ to the descended dual space `fixedDual`, identifying the normalized form `FixedForm` with the Harris alternating form. Left multiplication by each $b\in A$ becomes pullback along a specified operator $a(b)$ on the original space.

Suppose Frobenius $F$ commutes with the period operator $\pi$ and with the $a(b)$, and the embedding of $J$ intertwines its Frobenius with $\sigma$. Suppose also the polarization operator $B$ satisfies $F(B\ell)=pB(\Phi\ell)$ for dual Frobenius $\Phi$. Let $d$ be the normalization of the fixed form and let $c\in J$ have image $d/\sigma(d)$, with $pc\ne 0$.

The definition `operator` transports `fixedF` by this equivalence. Bijectivity and semilinearity follow from the corresponding facts on the fixed space. The left-action identity follows by commuting dual Frobenius with precomposition, and `FixedForm.step` gives the multiplier $pc$ in the convention of `PeriodOperator`. For the resulting point $\delta$, `frame_phi` identifies `virtualPhi` with the descended operator in these coordinates. Iteration and `fixedF_period` give `frame_period`, the identity after precomposition with $\pi$ at the full period. The existence of the initial isometry is an assumption here.
