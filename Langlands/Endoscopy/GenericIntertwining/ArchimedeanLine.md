# Specialization on smooth induced sections

This module gives a conditional reduction of the two functional equations of AGIKMS, arXiv:2410.13504v3, Theorem 1.8.1 (p. 27). It uses the Jacquet integral of §1.8 (pp. 26–27), the local coefficient method of §2.1 (pp. 36–38), and the signed product of maximal coefficients in §§2.2–2.3. It implements this reduction for the smooth real reductive model in `ArchimedeanModels`. A complex variable parametrizes the inducing exponents, with the desired representation at zero.

## Compact restriction and the integral

`Flat` means that the restriction of the section to the maximal compact subgroup is independent of the parameter. For minimal parabolics, `hasFlatLifts_of_minimal` constructs a flat family through every section by the exponential multiplier of `Archimedean.twistInducedSection`. The multiplier is one on the compact subgroup and identically one at parameter zero. The general reduction takes `HasFlatLifts` as input. When the representative of $\epsilon$ lies in the compact subgroup, `Flat.left` shows that $L(\epsilon)$ takes flat families to flat families by right multiplication of their arguments.

Inverting the argument of the source section gives the integral
$$
  \int_{c.\mathrm{domain}} \omega(F_z(n^{-1}c.\mathrm{long}))\,\chi(n)^{-1}\,d\mu_c(n).
$$
`Continues` requires absolute convergence and agreement with the specified functional on a nonempty open region, then holomorphic dependence of its evaluations on flat families on a connected open domain containing the region and zero. The input $\omega$ is an algebraic linear form on the Hilbert space. Only its values on section evaluations enter the integral. Use an extension of the smooth Whittaker form when it is originally defined on smooth vectors. Matching the cell, form, character and measure to the pinned datum is an external condition.

## Specialization

`WeylLift.Comparison` records the punctured coefficient equation $C\,\Omega_w J=\Lambda$ near a point of the domain, meromorphicity of the coefficient and unnormalized evaluations, the punctured normalization $J=rN$ near zero, continuity of normalized evaluations there and $Cr\to 1$. `ofArthur` supplies the scalar conditions for a stable signed table with an inversion list without repetitions. It uses the meromorphic coefficient product, `ArthurReduction.rescale` for the inverse of the original scalar, and `ClassicalTable.limit` for the product after decomposition.

`eval` propagates the identity on one flat family by `LocalCoefficientGerm.continueOn` and applies `specialize_one`. Neither scalar is evaluated separately at zero. `whittaker` applies the argument to the continued source functional on a flat lift of each section. `exceptional` uses the continued functional on the conjugate model applied to the translated family. This keeps $L(\epsilon)$ on the right of the latter functional. The conclusions are equalities of linear forms on the full smooth source. The initial coefficient equation, the analytic inputs and the identification of the operators with the prescribed intertwiners remain hypotheses.
