# Cohomology of an analytic module on an open subset

Let \(Y(\mathbb C)\) be the space of complex points of a complex scheme, and let \(U\) be an
analytic open. The holomorphic module restriction functor evaluates a module on each open of
\(U\) by evaluating it on the image of that open in \(Y(\mathbb C)\).

`complexAnalyticModuleRestrictScalarsIso` identifies the complex coefficient sheaf of the
restricted module with the restriction of the ambient complex coefficient sheaf. Its components
are the identity on sections. The two scalar actions agree because restriction of holomorphic
functions carries each constant function to the same constant. Both ways of restricting also
induce the same restriction maps and the same maps on sections for module morphisms.

The derived comparison `complexAnalyticModuleOpenCohomologyIso` applies
`OpenDerivedEvaluation.rightDerivedEvaluationIso` to the ambient complex coefficient sheaf.
It then uses the coefficient sheaf isomorphism to identify the resulting ordinary cohomology
on \(U\) with the complex cohomology of the restricted holomorphic module, in every degree.
