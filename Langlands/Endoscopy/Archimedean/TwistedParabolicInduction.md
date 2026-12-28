# Unitary parabolic induction from a twisted Levi

Let $P$ be a real parabolic pair with full Levi $M$ and unipotent radical $N$. For twisted spaces $C$ of $M$ and $B$ of $G$, `IsTwistedParabolic P B C ι` requires the map $\iota:C\to B$ to respect both translations by $M$ and every $\operatorname{ad}(\iota(a))$ to preserve $N$ in both directions. Equivariance also identifies the action on $M$ with $\operatorname{ad}(a)$.

Use a topological $B$, a continuous unitary character $\omega$ and an $\omega|_M$-representation $\sigma$ on $C$. `OmegaRepresentation.IsUnitary` requires unitarity of the ordinary action and of each twisted operator. Assume this and that $\sigma$ acts on the split component by the imaginary exponent $\nu$. The ordinary representation $\pi$ is normalized induction using $\sigma$ restricted to the zero Levi and exponent $\nu$.

`IsTwistedInduction` specifies an operator at an arbitrary point $\delta$ of $B$, with the covariance of `TwistedIntertwiner`. Extend it by left translation. At every $\iota(a)$ this extension must be the positive unitary transport `IsLeviTransport` for $\operatorname{ad}(\iota(a))$, $\omega$ and the actual operator $\sigma(a)$. `TwistedParabolicInductionStatement` asserts existence and uniqueness at each $\delta$, unitarity of the extension and equality of the extended operators for all choices of $\delta$. Multiplying the twisted operators of $\sigma$ by a phase multiplies the induced point operator by that phase as well.

## Origin of the normalization

Waldspurger, *La formule des traces locale tordue*, §2.5, p. 37, (3), gives the section formula for twisted induction used in Mœglin–Waldspurger IV.1.4, p. 433. At $\gamma=\iota(a)$ take $\gamma'=\gamma$ in that formula. Passing from right translations to left translations by inverting the section argument gives, for $\theta=\operatorname{ad}(\gamma)$,

$$ (U_\gamma F)(\theta x)=c\,\omega(x^{-1})\,\sigma(a) F(x). $$

In the compact Hilbert model, requiring $c>0$ and $U_\gamma$ unitary determines the operator. If a section has nonzero transported Hilbert norm, comparison of norms also determines $c$. On the zero space every positive $c$ yields the same operator. The assertion concerns uniqueness of the operator and omits the determinant calculation for the scalar. This unitary case gives the operators for the imaginary parameters of the trace transform. The statement does not compare characters for different parabolic pairs.
