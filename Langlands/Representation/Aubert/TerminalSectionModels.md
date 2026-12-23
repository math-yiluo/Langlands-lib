# The two section families

`Langlands.Aubert.ActualCutComplex.sectionFamily` realizes the matrix diagram
as a family of sections with pointwise transitions. For a shape $B$ the
coefficient is the actual Jacquet module. The inverse of `B.jacquetModuleEquiv`
identifies it with ordinary coinvariants by the ambient unipotent subgroup.
`Transition.inducing_mk` gives the coefficient action on representatives.
The terms are already smooth functions, and applying `Transition.quotient`
to an equality of values proves the transition rule. The compactness of the
left quotients follows from `Parabolic.parabolicQuotientCompact`.

`Langlands.Aubert.General.Complex.sectionFamily` does the same for the
normalized composite associated with a family of semidirect decompositions.
It uses `termEquiv` to cancel the half-modulus factors and the inverse of
`Jacquet.Localization.trivialEquiv` to pass from ordinary coinvariants to
the trivial-character localization. The action on representatives is then
definitional. Applying `Jacquet.Localization.transitionLinear` to an equality
of values gives the transition rule in this model.
