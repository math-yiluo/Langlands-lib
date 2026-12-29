# Dilation and compact cutoffs for the regular Fourier kernel

`Stationary.common_integral` is the test-function reduction for the stationary phase formula of Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.1–4. It follows from the kernel representation and regularity axioms with the positive Fourier convention of `LieKernel.Comparison`.

Write $B$ for the invariant pairing, $\delta$ for `lieDiscriminantFactor`, and $A,b$ for the ambient and toral constants of a normalization. For fixed regular $x,y$, any nonzero $a$, and all compact open additive subgroups $L$ contained in a sufficiently small neighborhood of zero, put

$$
I=\int_{T_x\backslash G} 1_{L^\perp}(g^{-1}x)\,\psi(B(g^{-1}x,ay))\,d\nu_x(g).
$$

The Lean result gives

$$
\widehat i(ax,y)=\frac{b(y)}{A}\delta(ax)\delta(y)I,\qquad
\widehat i(x,ay)=\frac{b(y)}{A}\delta(x)\delta(ay)I.
$$

In `density_orbit` one evaluates the representing identity on the indicator of a coset. Local constancy of the density follows from `RegularProof.regular` and the local constancy of the kernel on regular pairs. On the Fourier side `fourierLatticeCoset` supplies the character times the annihilator indicator. The volume of the input lattice is finite and nonzero, so it cancels. Absolute convergence of the resulting orbital integral is `integrable_wave`.

For the first identity use the coset $y+a^{-1}L$, for the second $ay+L$. The equivariant linear automorphism given by $a$ preserves regularity and stabilizers by `ChangeCartan`. The toral factors agree by coherence and uniqueness of normalization. `Kernel.measures_congr_ν` transports the quotient measures, and bilinearity gives `wave_scale`, identifying the cutoff and phase after this transport. The separate lemma `factor_scale` computes the discriminant change from the scalar determinant on the quotient by the Lie centralizer.
