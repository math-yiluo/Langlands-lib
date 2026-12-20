# A product of simple charts

`InversionField.ChartReduction` gives sufficient conditions for computing an ambient integral along a nonempty word of rank-one steps. It combines the induction in stages and product argument of AGIKMS, arXiv:2410.13504v3, §2.1, with the nonarchimedean simple calculations for (S1′) in §§2.6–2.7. It is conditional on a geometric decomposition, including convergence of the indicated integrals.

The indices include a `Lift.Segment`, hence the inducing action, operator, source functional and target functional. The spectral variable $t$ is common to the word. A simple step uses a pair of refinements of a common outer parabolic, a compact lift in its Levi, the inner and ambient weak integral formulas, and two outer Jacquet formulas on the same cell. For every inner section and its image, `HasRankOneChart` provides the split or unitary chart at the step's multiple of $t$. This includes the inducing character, the prescribed grades, the convergence strip and the Jacquet values on the source and a target difference. The inner coefficient is computed by `InversionField.restriction`.

`ChartReduction.reduces` uses this calculation in `WeylReduction.inner`. At an internal vertex the three ambient integrals and the measured product chart give a composite reduction by `LiftProduct.Split.reduces`. The intermediate functional is shared and the target is pulled back by the correction for the product of representatives. Concatenation keeps the order of the operators.

`ChartReduction.coefficient` takes $t=dz$ and applies `ShahidiStep.comparison`. The maximal inversion fields must be a permutation of the concatenated fields. The list of requested grades must contain each regraded weight, with no repetition. With $g$ the resulting grouped grades, the identity on every ambient section $f$ is

$$
 \lambda(w,\bar\psi)^{-1}\prod_{b\in g}\gamma_b(b.\mathrm{weight}\,dz)\,\Omega'(Jf)=\Omega(f).
$$

Both the gamma factors and the Weyl constants use the conjugate character. The chart hypotheses select the opposite pinning. Passage to the original pinning and continuation away from the region of convergence are separate issues.
