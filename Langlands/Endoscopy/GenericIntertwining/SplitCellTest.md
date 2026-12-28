# Computing the continued Jacquet test in split root coordinates

This is the split rank-one calculation of the two Jacquet tests in
`RankOneRestriction`, for the nonarchimedean reduction of AGIKMS v3
Theorem 1.8.1. `SplitCell` requires that the root parametrization cover
the Jacquet integration domain and transport the measure and character.
It identifies the long representative for the **Jacquet** integral.
The Weyl integral has its own representative in `RankOneChart`.

`SplitWeight` is a scalar covariance condition on the inflated inducing
action, including the positive half modulus. Restricting any section
along the continuous group homomorphism and applying the functional
then gives an \(\mathrm{SL}_2\) section. Its right stabilizer contains
the preimage of the original open stabilizer.

`compact_difference` uses `SL2.exists_difference_chart` and `SL2.family`.
On the root chart, the translate minus the section is the negative of
the Schwartz–Bruhat test in that lemma. The continuous image of its
compact support contains the support of the scalar difference on the
whole Jacquet domain, by surjectivity. This step does not require the
chart to be injective.

`jacquetValue` changes variables in an absolutely convergent Jacquet
integral. The inverse character becomes \(\psi(-b)\).
`targetValue` applies this change of variables to `difference_integral`
on an unramified line with flat extensions. For every parameter \(z\)
of the continuation domain and every shift \(t\) the result is
\((\psi(t)-1)\Omega_z(f)\). The sign corresponds to taking the right
translate minus the original section. No absolute convergence of the
undifferenced target at \(z\) is required.
