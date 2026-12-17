# Concentration and Hom comparison by Verdier duality

`Langlands.Geometry.Perverse.lisseVerdierDual` proves
`LisseVerdierDualStatement` for smooth schemes of relative dimension $d$
under its field, finiteness and separatedness hypotheses.

The proof takes a locally free module $P$ whose degree-zero complex forms
an exact pairing with the original $B=M[0]$. This is supplied by
`ProEtale.IsLocallyFree.exists_exactPairing_singleFunctor`. In the ambient
derived category this turns the internal Hom from $B$ into tensor product
with $P[0]$. By `dualizingComplexSmoothIso` and the shift isomorphism for
single complexes, the dualizing complex is the Tate twist $T$ of exponent
$d$ in degree $-2d$. Local freeness of $P$ gives the derived tensor comparison
`singleFunctorTensorObjIso`, so the module realizing the dual is $P\otimes T$
in that same degree.

For each source $A$, postcompose with the constructible biduality isomorphism
of $B$ from `isIso_verdierBiduality`. Apply the inverse Hom equivalence for
`boundedConstructibleTensorIhomAdjunction` with left tensor factor the
Verdier dual of $B$. This gives the bijection in the statement.
