# Changing spectral coordinates in orbital densities

Arthur, *A stable trace formula III*, §5, pp. 69–70, uses the expression
of endoscopic orbital integrals as finite combinations of invariant ones
to obtain the integral side of (5.5). The following is a sufficient
analytic criterion for this step when the coordinates of the two spectral
expansions may differ. It gives integrable densities, which suffice for
`vanishes_on_slice`. Smoothness and the spectral change of basis itself
are separate issues.

Let \(\sigma:(S,\nu)\to(T,\mu)\) preserve measure, with \(\nu\) finite,
and let \(w\) be a complex integrable weight on \(S\). Then
`exists_density_map` gives a single integrable \(\rho\) such that
\[
  \int_S w(s)g(\sigma(s))\,d\nu(s) = \int_T \rho(t)g(t)\,d\mu(t)
\]
for every measurable complex \(g\) with integrable left integrand. The
right integrand is integrable as well. The proof factors the conditional
expectation of \(w\) for the pulled back sigma algebra through \(\sigma\).
In the conditional expectation of the product, the other factor can
be taken outside by real bilinearity of complex multiplication. The
integral identity follows by changing measure. This works also for maps
with nontrivial fibres.

`FourierDensity.reindex` starts with a Fourier representation of a form
\(J\) by \(w(s)\) against \(\psi_f(b(s))\). Assume a finite expansion
\[
   \psi_f(b(s)) = \sum_i a_i(s)\varphi_f(e(\sigma_i(s)))
\]
with measure-preserving maps to the same compact Borel parameter space,
integrable \(w a_i\) and continuous \(t\mapsto\varphi_f(e(t))\) for
each test. Compactness gives boundedness. Applying `exists_density_map`
to each weighted term and adding the resulting densities puts \(J\) in
`densityForms`, the submodule of forms with an integrable density for
\(\varphi\). The submodule laws use linearity of the integral on
integrable functions. Thus `fourierDensity_of_span` applies to every
finite combination of these forms, even for an infinite generating set.
