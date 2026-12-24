# Topology of opposite representatives

For a Weyl lift \(w:P\to Q\) admitting opposite representatives,
`complementHomeomorph` identifies \(N_Q\cap w\bar N_P w^{-1}\) with the
left quotient of \(N_Q\) by \(N_Q\cap wN_Pw^{-1}\). Its underlying map
is `complementEquiv` of `ArchimedeanOppositeProduct`. Multiplication
on the right by a complementary element agrees with right translation
on the quotient.

Both subgroups are closed by continuity of conjugation and closedness
of the radicals. Hence the complement is a second countable locally
compact group and the quotient is Hausdorff and locally compact. The
complement acts transitively on the quotient by inverse right translations.
Joint continuity follows from `QuotientIntegration.rightShear` and
transitivity follows from the bijection. Mathlib's open mapping theorem
`isOpenMap_smul_of_sigmaCompact` makes the orbit map at the identity
coset open. Precomposing with inversion gives the required open map.
Continuity in the forward direction follows from the quotient projection.
