# Conjugation of the GL coefficient on the original Levi

This is a calculation for the fixed-lift pullback of the integral of AGIKMS v3 §1.7, p. 24. It builds on the GL local coefficient in the sense of §2.1, p. 36, and the generic comparison of Theorem 1.8.1. We work over a nonarchimedean field with irreducible tempered GL blocks. The two rational presentations use the same additive character and self-dual Haar measure.

Write $t=-\bar s$. For the inverse permutation, the inversion corresponding to $(i,j)$ is $(wj,wi)$. Its parameter difference at $wt$ is $\overline{s_i-s_j}$. In `gamma_factor` the unitary pair factor conjugation theorem applies to the two blocks, and in reversed order to the dual polynomials after interchanging their tensor factors. Both L-polynomials are conjugated, the exponent of the epsilon monomial stays fixed, and its leading coefficient acquires the scalar $c_i^{n_j}c_j^{n_i}$, where $c_i$ is the central action of $-1$. This scalar is nonzero because the new leading coefficient is a unit. Conjugation commutes with the spectral point, polynomial evaluation with conjugated coefficients, and inversion. Multiplication over the inversion bijection proves `gamma_reflected`,

$$C_Y(wt)=Z\,\overline{C_X(s)},\qquad Z=\prod_{i<j,\,wi>wj}c_i^{n_j}c_j^{n_i}\ne 0.$$

`targetJacquet` is the functional $\Lambda_t$ obtained by composing the Jacquet functional on the permuted standard model with `toPermuted`. Given the Jacquet families of a nonzero inducing Whittaker functional and its prescribed tensor transport, `reflected_coefficient` gives, for all $s$ sufficiently far in the forward chamber,

$$\overline{C_X(s)}\,\Omega_t(J_{P|Q}(t)g)=\Lambda_t(g).$$

Indeed, reflection carries that chamber into the convergence region of the return. Tempered unitarity supplies the central actions, and the translation factor on the right of `gamma_opposite` is exactly $Z$. Only $Z$ is cancelled. This calculation concerns the GL pair coefficients and does not use the classical rank-one inputs (S1′) or (S2′) of §2.6.
