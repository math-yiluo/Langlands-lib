# Finite sampling of discrete slices from bounded local expansions

The finite support assertion on the discrete side of (5.2) in Arthur,
*A stable trace formula III*, §5, pp. 65–68, motivates this sufficient
criterion in the recursive diagram of discrete distributions.

Let a family of tests be indexed by \(E\), with one Laurent polynomial
\(\varphi_f\) on a fixed complex torus for each \(f\in E\). At a single
site and radius, `Site.laurent_samples` restricts to any prescribed subset
of the discrete support. Assume `FiniteProfiles` for the components at
that radius and a common bound on the expansion lengths of the chosen
characters as linear combinations of evaluations of \(\varphi_f\).
The profile hypothesis gives pointwise finite visibility by
`Site.locallyFinite_of_profiles` applied to the inclusion of the subset.
`Torus.EvaluationSum.finite_samples` now gives a finite set of points
detecting all these characters on the family.

`Diagram.Parameters.LaurentDescent` specifies hypotheses on a class of
families with a common transform. At each family it requires the preceding
profile and expansion hypotheses for the chosen label, a common admissible
set of places controlling transfer, vanishing on the lower transfer
kernels, and lifts of active proper transfers in the class. The bound on
expansion lengths may change with the family. The argument uses only
pointwise finiteness at each radius, so the tests in a family need not
share a profile bound.

`LaurentDescent.sampled` applies the single-site result and uses common
places to obtain finitely many active classes for the family. For each of
these classes the lift has smaller rank. Induction gives `Sampled` at
each lift and hence at the original family. Its `vanish` and `comparisons`
lemmas then give common finite sampling for the discrete slices and the
level comparisons. The hypotheses on the families and Laurent transforms
are left explicit.
