# A polynomial lower bound from translated energy estimates

Consider symmetric operators \(D_i=i\pi(Y_i)\) of a complex enveloping
algebra representation with scalar center in an adapted basis. The domain
maps real linearly to a real inner product space by an inclusion and to a
second such space by a test \(J\). Both induced seminorms are complex
homogeneous. Assume `AlmostSymmetric` in the test pairing with a fixed
nonnegative coefficient.

Let \(v_x\) be unit eigenvectors of \(\sum_i D_i^2\) with eigenvalues
\(E(x)-1\ge0\), and write \(Q(x)=\|Jv_x\|^2\).
`polynomial_bound_of_translatedRayleighEnergy` assumes two more properties.

* On each set of bounded \(E\), the test \(Q\) has a positive uniform lower
  bound.
* For each \(g\) there is a constant \(C\) such that, for real \(e\) and
  positive \(a,t\), the bounds \(1\le e+aE(x)+tQ(x)\) for all \(x\) imply
  \[
  \|u\|^2\le(e+a)\|u\|^2+a\,\mathcal E_g(u)+Ct\|Ju\|^2
  \]
  for all domain vectors. Here \(\mathcal E_g\) is `translatedRayleighEnergy`,
  the energy in the inverse adjoint translate of the basis.

The conclusion is a positive uniform lower bound for \(E^m Q\) for some
natural number \(m\). The proof combines `nonempty_rayleighMinimizers`
with `false_of_scaled_rayleigh_eigenvectors`. Failure of the conclusion
produces weights \(a_n,t_n\) and points \(x_n\) with \(a_n E(x_n)=1\),
\(a_n\to0\), and the required inequalities for \(e_n=t_n Q(x_n)\to0\).
`RayleighSystem.rescale` multiplies each operator by \(\sqrt{a_n}\), so the
new sum of squares has eigenvalue \(1-a_n\) at the selected vector.
The translated energy acquires a factor \(a_n\). Multiplying the test by
\(\sqrt{t_n}\) gives squared norm \(e_n\) there. By bilinearity the
coefficient of the symmetry defect in this test acquires a factor
\(\sqrt{a_n}\), giving the auxiliary energy inequality eventually by
`AlmostSymmetric.energyBound`. These are the hypotheses of the scaled
eigenvector contradiction.
