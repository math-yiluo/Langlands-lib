# Continuity of covering stabilizer integrals

The stabilizer integral in the geometric expansion is taken over
\((V(F)\cap wP(F)w^{-1})\backslash V(\mathbb A)\), where \(V\) is the
target radical and \(w\) is a rational representative. Its integrand
evaluates the inducing function at the lifted rational element \(w^{-1}\),
the lifted radical variable, and the external covering argument.

The rational compatibility of the radical lift and invariance under the
lifted \(P(F)\) let `coverStabilizerIntegrand_mk` evaluate the integrand at
any representative. The quotient map is open, so the resulting integrand
is jointly continuous when the inducing function is continuous.
`coverStabilizerContinuity` proves absolute integrability and continuity
of the integral when the integrand is bounded by an integrable function
of the quotient variable times a continuous external weight. Covering
charts give countably generated neighbourhoods for dominated convergence.

For regular Eisenstein terms, `coverEisensteinStabilizerMajorant` uses the
linear unfolding majorant. A norm bound on each fibre of the covering
projection transfers the linear stabilizer estimate to the lifted
integrand with the same external matrix height power. This supplies a
majorant when the linear norm bound has a summable Eisenstein estimate.

The stabilizer quotient comes from the geometric lemma of Bernstein and
Lapid, *On the meromorphic continuation of Eisenstein series*, §6.10,
equation (6.17). [Journal article](https://doi.org/10.1090/jams/1020)
