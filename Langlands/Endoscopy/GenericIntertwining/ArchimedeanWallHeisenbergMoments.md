# Translated row moments in the central angle

This is an internal integral calculation for the multipliable direction in the rank-one comparison motivated by AGIKMS, Appendix A.6, p. 151. Use planar volume in $z$ and Lebesgue measure on $0<\theta<\pi$, denoted together by `reference`. Put $r=1+|z|^2$ and $u=e^{i(\theta-\pi/2)}$. The formulas are suggested by setting $t=r\cot\theta$ in the central variable of a Heisenberg radical. Then $2/(r+it)=2u\sin\theta/r$ and the absolute Jacobian in that variable is $r/(\sin\theta)^2$. The module computes directly in the new variables.

For $m\in\mathbb Z$ and $s\in\mathbb C$, `weight` and `entry` are

$$
W_{m,s}=r^{-s-1}(\sin\theta)^s u^m,\qquad h=2u\sin\theta/r.
$$

`integrable_weight` for $\Re s>0$ uses integrability of the constant planar moment and the real Fourier mode at $s+1$. The angle integral equals `centered` at $s+1$ by separating the phase at $-\pi/2$.

For $\Re s>0$, $\Im s\ne0$, and $e\in\{0,1\}$ of parity $m+1$, `translated` evaluates

$$
4\int W_{m,s}\,[h(a+bz)]^p\,[\bar h(b-a\bar z)]^q\, dz\,d\theta
=a^p b^q C_{m,e}(s) B_m(p,0)B_{-m}(q,0).
$$

Here $C$ is `constantMode` and $B$ is `blend` at $s$. Multiplying the kernel by $h$ contributes two and increases $m$ and $s$ by one. Multiplication by $\bar h$ decreases $m$ by one while increasing $s$ by one and contributing the same two. After these shifts the integral is a product. `ComplexKernel.integral_mixed` supplies its planar part at $s+p+q$, and `shifted_eq` evaluates the total scalar. The factor four is explicit in the assertion. The association of that measure with a particular root quotient is a separate geometric question.
