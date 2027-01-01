# Power convergence of geometric inertia defects

This local argument concerns the ramified geometric orbit in the order-one case of Halleck-Dubé, Lemma 16.20, pp. 158–159. An integral diagonalizer can be tested by its inertia defect acting on the pinned torus. The convergence criterion here is independent of the choice of diagonalizer.

For the spectral topology on the separable closure, `PowerDecay p x` means that $x^{p^n}$ tends to the identity in the coefficient topology. `smul_mem_modelPoints` shows that Galois action preserves the group of geometric integral points. For an inertia element $\sigma$ and an integral point $x$ in characteristic $p$, `powerDecay_inertia_defect` proves this convergence for $x\sigma(x)^{-1}$.

The proof lifts $x$ to an integral section and acts on its coefficients. The generic point of the resulting section is the Galois translate. Reduction commutes with this operation through the special fibre comparison, and the induced action on the residue field is trivial. The quotient of the two sections therefore reduces to the identity. `powerDecay_of_reduction` applies the power convergence lemma of `FacetMotionKernelImage` to this kernel and transports the limit to coefficient points by the base change homeomorphism.

Finally `PowerDecay.mem_of_sq_mem` proves that if $p$ is odd, $x$ has power decay and $x^2$ belongs to a closed subgroup, then $x$ itself belongs to it. Indeed $x^{1-p^n}$ lies in the subgroup for every $n$ and tends to $x$.
