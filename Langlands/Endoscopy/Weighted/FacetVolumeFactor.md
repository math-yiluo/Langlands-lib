# Normalized volumes from the images of the residual actions

`Inherited.At.volume_eq` proves the first clause of
[`HeightLawStatement`](FacetHeightLaw.md). Two full compacts at \(v\)
that reduce onto the same residual group with its given actions have equal
volumes when each special compact at \(v_0\) has volume one. The proof
needs neither a choice of parabolic nor a comparison of heights.

## The volume factor

For a residual group \(Z\) at \(v\), let \(A(Z)\) be the image of its
action on all grades together, the range of `Z.gradePerm`. Write
\(n_v=|\texttt{t.grade}\ v\ 0|\). Define `Residual.volumeFactor` by
\[
  c(Z)=\frac{|A(Z)|}{\sqrt{n_v}}.
\]
This expression comes from separating the terms at the two positions in
[`Inherited.At.volume_mul_card`](FacetHeightLawAssembly.md). An element
acting trivially on every grade contributes nothing to the index of the
grade kernel, which explains the use of the image.

The definition uses `Nat.card` and real division over an arbitrary field
\(k\). The assertions about positivity and volumes assume \(k\) finite.
The image is finite because \(Z\) is finite, and contains the identity.
The depth-zero grade is finite by `finiteGrade` and contains zero.
Thus `Residual.volumeFactor_pos` gives \(c(Z)>0\).

## A single field

Take \(U : Y.\texttt{At}\ Z\) and a reduction of the same chart at the
special position \(v_0\) onto \(M\). Assume `WaldspurgerGood N (ringChar k)`,
character rank at most \(N\), and `t.Position` at \(v_0\) and \(v\).
The Haar measure in `U.volume` gives the integral points of the base
model mass one. By [grade-kernel openness](FacetGradeKernelOpenProof.md)
and [the grade-kernel volume identity](FacetGradeKernelVolumeProof.md),
`volume_mul_card` gives
\[
  \operatorname{vol}(U)\, |A(M)|\sqrt{n_v}
    = |A(Z)|\sqrt{n_{v_0}} .
\]
`Inherited.At.volume_eq_div` clears the positive denominators to deduce
\(\operatorname{vol}(U)=c(Z)/c(M)\).

## A common denominator for two fields

Use `specialTameStatement` in the first chart to obtain the denominator
condition on the root values at \(v_0\). Choose a standard geometric
grading \(\Gamma\) there by `standardGeometricGrading`. The theorem
`geometricDescent` supplies a residual group \(M\) and a grading \(L\)
descending from \(\Gamma\).

The auxiliary lemma `baseReduction` gives geometric reduction for **every**
such \(\Gamma\) and \(L\). In its proof, `originSurjective_of_parameters`
uses [`OriginFibre.tameParametersStatement`](FacetOriginParametersProof.md)
to obtain surjectivity. Together with the origin model and shift, fixer
integrality, the inertia and Frobenius conditions, equivariance and kernel
openness, this gives `geometricPointReduction_of_origin` its inputs.
`geometricFixerReduction_of_point` and `geometricReduction_of_fixer` then
give the reduction onto the descended group.

Apply this lemma to both charts with the same \(\Gamma\) and \(L\). Their
base reductions give the same \(c(M)\), while the given reductions at \(v\)
already give the same \(c(Z)\). Applying `volume_eq_div` twice proves the
comparison. The argument places no condition on the denominators at \(v\).
