# The opposite real charts in a split root subgroup

`Wall.RootMap w H ι` records a continuous homomorphism from $\mathrm{SL}_2(F)$, for an `RCLike` field, compatible with the compact subgroup, the two radicals and the diagonal $\operatorname{diag}(e^t,e^{-t})$ in direction $H$. Here the representative of the Weyl lift is the identity. The forward quotient coordinate is the class of the lower unipotent at $x$ and the backward coordinate is the class of the upper unipotent at $-x$, mapped by $ι$. Both are continuous. The lift's conjugation law transports the negative diagonal to the direction $-\mathrm{split}^{-1}H$ of the other parabolic.

For $F=\mathbb R$ these data give an explicit calculation of the representative in the same-Levi integral of AGIKMS, Appendix A.6, p. 151. Write $R(t)$ for the rotation with first column $(\cos t,\sin t)$, $D(a)=\operatorname{diag}(a,a^{-1})$, and $U,L$ for the upper and lower unipotents. Put $s=\sin\theta$, $c=\cos\theta$ for $0<\theta<\pi$. Then

$$
L(c/s)^{-1}=R(\theta-\pi/2)D(1/s)U(-cs),\qquad
U(-c/s)^{-1}=R(\theta-\pi/2)D(s)L(cs).
$$

`lower_inverse` and `upper_inverse` prove these identities entry by entry, using $s>0$ and $c^2+s^2=1$. The rotation is continuous, additive into the group, unitary and $2\pi$-periodic. Its value at $\pi$ is $-I$, an involution. Consequently `halfTurn` reduces the parity hypothesis to the given scalar action of the image of $-I$ in the zero Levi.

`source` and `target` apply the homomorphism to these identities. Given the respective half-sum evaluations $\rho_P(H)=1$ and $\rho_Q(-\mathrm{split}^{-1}H)=1$, they give cotangent charts with the same rotation and with the pushforwards of real Lebesgue measure. The identification of these pushforwards with measures specified independently on the quotients is a separate question.
