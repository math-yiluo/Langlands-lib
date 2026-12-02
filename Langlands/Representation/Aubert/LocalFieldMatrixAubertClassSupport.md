# Constituent support of the matrix Aubert image

`factorMap_support_subset` converts containment of actual irreducible
subquotients of finite-length representations to containment of the
supports of their Jordan–Hölder factor vectors. It uses
`factorMap_ofRepresentation` and
`mem_support_compositionFactors_iff_isSubquotient` to test an
irreducible isomorphism class using an actual representative.

`factorMap_matrixAubert_support` applies this comparison to a subquotient
of a normalized induction \(P\) of a finite-length quasicuspidal Levi
module. For each shape \(C\), `localFieldMatrixQuasicuspidalCutConstituentSupport`
bounds the constituent support of the normalized \(i_C r_C\) term by the
constituents of \(P\). A coefficient outside that support is zero in
every term. Expanding the alternating operator and applying the linear
factor map shows that this coefficient is zero in the full signed sum.
[Quasicuspidal cut support](General/LocalFieldMatrixQuasicuspidalCutClassProof.md)
