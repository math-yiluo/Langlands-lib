# Smooth Levi tests in the compact picture

The compact-picture Haar coordinates give \(g=k m \exp(H)n(k')^{-1}\).
`ParabolicPair.inducedLeviTest` integrates the coefficient
\[
w(km\exp(H)n(k')^{-1})\,\exp\bigl(\nu(H)+\rho(H)\bigr)
\]
over the split slice and the nilradical with their product measure, retaining the zero
Levi variable \(m\). The coefficients have common compact support in the integration
variables and in \(m\). Indeed, \(m\exp(H)n\) lies in
\(K\,\operatorname{supp}(w)\,K\) wherever the coefficient is nonzero. Its preimage under
the closed embedding of the inducing slice is compact.

The tests are jointly continuous in \(k,k',m\). If the weight is the restriction
of a smooth ambient test, each Levi test is smooth in \(m\). In the exponential
chart at \(m_0\), the integrand is a smooth function of \(X\) evaluated at a
left and right translate of \(m_0\exp(X)\). Exponential charts at the translating
elements give joint continuity of each derivative in \(X\).
`contDiff_integral_family` then gives smoothness of the integral. The full-slice
test-function criterion on the zero Levi subgroup applies to this smooth
compactly supported function.

The coefficient comes from the normalized compact-picture action in
`InducedCompactPictureAction` and the product coordinates in
`ParabolicLeviSliceCoordinates`.
