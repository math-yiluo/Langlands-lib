# A power estimate on the common domain of infinitesimal operators

Let \(D_i=i\pi(Y_i)\) be symmetric operators in an adapted basis and write
\(\Delta=\sum_iD_i^2\). Let \(j\) denote the injective map to the ambient
inner product space and \(J\) the auxiliary test, both with complex
homogeneous norms. Suppose the center acts by scalars, the individual
operators have uniformly bounded symmetry defect in the test pairing,
\(\Delta\) is symmetric in this pairing, and every domain vector admits
a finite spectral expansion for \(\Delta\).

Let \(T\) represent the squared test norm by
\(\langle jTu,ju\rangle=\|Ju\|^2\). Assume \(j(a\Delta+tT)\) has dense
range for every positive \(a,t\). `HasWeakRayleighTranslates` requires
that for each \(g\) and vector \(u\) there are `WeakData` \((w,y,F)\)
with \(\|w\|=\|ju\|\), sum of squared derivative norms equal to the
energy in the inverse adjoint translate of the basis, and
\(\|F\|^2\le C_g\|Ju\|^2\) for a constant independent of \(u\).

Under these assumptions `exists_power_bound_of_weakRayleighTranslates`
turns a uniform positive lower bound for \(\|Ju\|^2\) on each set of unit
vectors of bounded energy into an estimate
\[
\|ju\|\le C\|J(1+\Delta)^m u\|
\]
on the whole domain for some natural number \(m\) and positive \(C\).

The proof uses the family of all unit eigenvectors with shifted energy
\(1+r\) at eigenvalue \(r\). The energy identity gives \(r\ge0\).
`HasEigenExpansion.weighted` extends the weighted inequalities from this
family to the domain. `WeakData.lower` transfers them to the weak data,
so `polynomial_bound_of_translatedRayleighEnergy` gives a polynomial
lower bound on the family. `HasEigenExpansion.power` extends it to the
domain, and taking square roots gives the displayed estimate.
