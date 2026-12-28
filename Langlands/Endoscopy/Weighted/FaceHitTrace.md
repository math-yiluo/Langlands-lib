# Fourier coefficients on a Levi face

For a Levi $N$, let $W$ be its flat and let $W_0$ be the flat of the bottom Levi. Use the projected cocharacter lattice $\Lambda$ of `InvariantCut.faceLattice` in $W_0\cap W^\perp$. For an ambient parameter $\eta$, a face $Q$ and a labelled table, `faceHitTrace` evaluates the finite coefficient of `ClassLabels.hitTrace` at the orthogonal projection of $\eta$. Its scale before Fourier inversion is $c\,\mathrm{covol}(\Lambda)$, with the further factors $q^r$ and the table's common density as in `HitTrace`. Equality on the invariants of the table suffices for equality of two such coefficients by `faceHitTrace_eq`.

Suppose $Q$ has face space $W$, the row $B$ has integral heights and measurable differences, and the coefficient for the labelling character has common value $z$ at every parameter in general position. For the finite labelling group $S$, `faceHitTrace_count` proves

$$z=\frac{c q^r}{\# S}\,B.\mathrm{value}(N).$$

This is an application of `LeviBlock.count_of_truncated` to heights based at a chamber containing $Q$. The base height projects into $\Lambda$ by integrality, so the change of base preserves every truncated mass by `IntegralBase.truncatedFace`. The discrete lattice has a fundamental domain of nonzero volume. Almost every point lifts to a parameter in general position by `ae_lift_inGeneralPosition`. At these points the assumed equality and `hitTrace_spectrum` supply the Fourier equations required by the integral formula. The volume of the domain cancels the covolume in the chosen scale.
