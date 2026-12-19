# Constructing labelled operators from restricted integrals

`KPLineExpansion.asymptotic` uses `LineAsymptotic.of_fourier` separately on each correction. The weighted Fourier sums at escaping frequencies tend to zero and the sums at frequency zero give the line traces.

For the main implication, use `kpOrdinaryRestrictedProduct` under the local residual hypothesis to choose a common positive Haar ratio $c$. Take the decomposition, ordinary labels $d_0$ and kernels $g$ from the restricted comparison. Let $B(h)$ be the outside fixed operator for the kernel $h$ given by the product formula, and let $M_a$ project onto the closed sum with ordinary label $a$. Use
$$
 L(a,s)=B(g(a,s)) M_a .
$$
Its range remains outside fixed. Both factors commute with the finite actions at the chosen places. The discrete compression of a finite test followed in the product by $L(a,s)$ is trace class by the product formula and `kpOrdinaryLabelProjection`.

The restricted action is $c$ times the finite product composed with $B(g(a,s))$. Cancelling $c$ against the denominator in the normalized projected test identifies the two ambient operators before truncation. The same cutoffs, heights and corrections therefore work.

A positive matched weight at $P$ forces $d_0(P)=a$ and a nonzero unprojected weight, by the scalar formula of `kpOrdinaryLabelProjection`. Use the product formula again to obtain an isometrically occurring infinite factor. The weight on the witnessing tuple factors as the infinite trace times the finite characters, so this trace is nonzero on some kernel at $d_0(P)$. Apply `KPOrdinaryArchTrace`. For arbitrary finite tests with local character values one, the finite product drops out. The projection kills the other labels and leaves exactly the infinite trace, hence the required phase times the covering square trace, at $d_0(P)$.
