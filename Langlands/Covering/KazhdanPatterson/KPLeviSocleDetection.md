# First adjunction and simple socles for covered Levi induction

The normalized Jacquet functor \(r_I^K\) is left adjoint to
normalized induction \(i_I^K\) for the covered standard Levis.
The lifted radical is a limit of compact subgroups, so it is
unimodular and the first adjunction for the semidirect
decomposition applies. Transport along the equivalence between
the embedded Levi in \(M_K\) and \(M_I\) gives `kpLeviFirstAdjunction`.

An embedding of an irreducible representation \(V\) in
\(i_I^K\rho\) is nonzero. Its adjoint \(r_I^K V\to\rho\)
is nonzero since the adjunction maps zero to zero. When \(\rho\)
is irreducible this is an actual surjection.

If \(i_I^K\rho\) has finite length and \(\rho\) has multiplicity
one in \(r_I^K i_I^K\rho\), the induction is nonzero.
It has an irreducible subrepresentation by finite length.
Exactness of Jacquet restriction and the surjections from the
Jacquet modules of all irreducible subrepresentations give the
hypotheses of `isIrreducibleSocle_of_exactImage`. The resulting
socle is irreducible, with a unique embedding image and
Jordan–Hölder multiplicity one.
