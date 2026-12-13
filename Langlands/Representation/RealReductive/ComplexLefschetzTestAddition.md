# Addition of complex Lefschetz tests

`HasComplexLefschetzTest` packages the conditions needed for induction on a twisted coefficient trace. The compact density is the trace function times `lefschetzTraceFactor`, by cyclicity of trace. The property requires one bi-finite test with the prescribed support, trace agreement on irreducibles and the two regular orbital integral identities.

The zero function works for the zero trace. Addition preserves the support condition by the union bound on topological supports. The two trace identities add by `HasTwistedTraceOn.add`, with the common determinant factor distributed over the sum. For each regular norm the two orbit functions are integrable by `UnitaryEulerPoincare.integrable_twistedOrbitFunction`, using regularity of the quotient measure from compatibility. Their integrals therefore add, including after multiplication by the fixed centralizer mass. This is the closure property required for `twistedCasimirTraceInduction`.
