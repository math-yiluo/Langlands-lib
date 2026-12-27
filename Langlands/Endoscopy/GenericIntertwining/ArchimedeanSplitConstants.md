# The exact constant in a split gallery

This is a derived criterion for the two equations of AGIKMS v3, Theorem 1.8.1, p. 27, with the normalization in §1.7 and the decomposition into steps in §§2.1–2.3. The split presentation, the inducing datum, a Levi symmetry and cuspidal Jacquet existence are hypotheses. Each wall has a nonnegative relative measure scale $q_\alpha$ and a complex unit $k_\alpha$ multiplying its pinned spectral factor. Write $C$ for the directions crossed from the base label to $j$.

`SplitPresentation.scaleProduct q j` is the product of the $q_\alpha$ over $C$, viewed in $\mathbb C$. `SplitPresentation.comparison_constants` gives an integral comparison at the imaginary parameter with correction

$$
  \frac{\prod_{\alpha\in C} q_\alpha}{\prod_{\alpha\in C} k_\alpha}.
$$

Indeed, `stable_of_symmetry` gives the stability used in `StableAt.splitWeight_prod`. This cancels the spectral part of the gallery calculation in `SplitWalls.atLabel`. The finite product of quotients is the displayed quotient, and uniqueness for the integral family transfers the result to every family with the same normalization and label measure.

`JacquetComparison.whittaker_iff` shows that the literal equation for specified entire Jacquet families holds exactly when the comparison scalar is one. Uniqueness identifies the source with the nonzero source of the comparison. If the literal equation holds, evaluating the corrected equation shows that multiplication by the scalar fixes every source value. A scalar different from one would force the source to vanish. The converse follows by removing the unit scalar.

Consequently `whittaker_iff_constants` and `exceptional_iff_constants` characterize the two equations by equality of the two products. Their denominator is nonzero because every $k_\alpha$ is a unit. For the exceptional case `left_entire` transports the entire family at the same-chamber label $\varepsilon$ to the base label by precomposition with $L(\varepsilon)$. The criterion permits cancellation among distinct directions. It does not identify the measure scales or evaluate the field constants of a particular pinning.
