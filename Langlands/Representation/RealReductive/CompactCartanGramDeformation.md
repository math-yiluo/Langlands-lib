# Gram operators on a ray of lowest Verma modules

For real $t$ put $r=1+t^2$. The parameter `gramParameter` is $r^2\lambda$ and the scalar `gramScale` is $c=r^{-1}$. These choices give the original parameter at zero and allow a continuous family of nonzero scaling factors tending to zero at positive infinity.

`IsGramRootFamily.operators` assumes an imaginary strictly dominant $\lambda$, a positive system on a compact Cartan given by a chamber element, a family of root vectors as in `IsGramRootFamily`, and normalized invariant Hermitian forms on the deformed Verma modules. It proves `GramOperators` for the operators $c d(E_i)$ and $c d(-\overline{E_i})$ on the canonical generators. The forms supply the adjunction, and negative roots annihilate the generators.

For this internal application of the Gram recursion, the mixed brackets contribute $c$ times a fixed scalar multiplying a scaled root operator. The matching bracket acts on a word of total weight shift $\delta$ by

$$
c^2(-i a_i)(r^2\lambda+\rho+\delta)(H_i)
= a_i\operatorname{Im}\lambda(H_i) + c^2(-i a_i)(\rho+\delta)(H_i).
$$

Here $H_i$ is the trace dual and $a_i$ is the real coefficient supplied by the root plane. Strict dominance gives the sign of the limit, and the formula proves continuity for each word.
