# Whittaker equations from maximal steps with a change of pinning

This is a conditional nonarchimedean reduction for the classical case of AGIKMS, arXiv:2410.13504v3, Theorem 1.8.1, using §§2.1–2.3 and the opposite-pinning formula (S1′) in §2.6. It treats the range admitting the rank-one integral comparisons of `PinnedChart`.

At a single parameter $z$, `PairAssembly.PinnedSteps` requires the full lift and its segment of two functionals and an operator to be carried by a conjugator in the empty case. Otherwise it gives a relation `S` on segments that splits along signed reduced paths. Each maximal move in the relation has a `PinnedChart` at $z$. This includes the original and shifted measures, the action of the inverse central discrepancy by the determinant multiplier, and the grade comparisons for the shifted integrals.

`PinnedSteps.coefficient` proves

$$
  \left(\prod_{r\in\operatorname{Inv}(\sigma)} C_r(z)\right)
    \Omega^w_z(J_z f) = \Omega_z(f).
$$

In the empty case `Carried.coefficient` supplies the factor one. In the other case `PinnedChart.coefficient` transfers the rank-one computation to the original representative at every maximal step. `SignedPermutation.coefficient_of_maximal` composes the resulting identities. Reindexing the finite product allows any duplicate-free enumeration of the inversions.

`PinnedLine` requires these data on a punctured neighbourhood of a point $s$ in the domain of `LineEvaluations`. `PinnedLine.comparison` combines the coefficient identity with meromorphicity and the normalization $R_z=r(z)^{-1}J_z$ near zero, using the Arthur factor decomposition for the original pinning. `PinnedLine.whittaker` then uses transport of the pairs to give the limit of the product with $r$ and specializes to $\Omega^w_0(R_0 f)=\Omega_0(f)$.

`PinnedLine.exceptional` instead applies the comparison to $w\varepsilon^{-1}$. It uses a permutation of the inversion fields and equality of the two $L$-values and epsilon value as punctured germs to keep the original normalizing scalar. Translation by $\varepsilon$ and specialization yield `Lift.ExceptionalEquation` with the translated operator and target.

These arguments require the splitting data, charts and factor comparisons, transport, and the analytic hypotheses of `LineEvaluations` and the normalization. They do not construct charts for arbitrary supercuspidal inducing data.
