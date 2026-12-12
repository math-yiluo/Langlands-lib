# Finite local models from potential good reduction

The localization at a finite place maps to the spectral integers of any
algebraic extension of the completion. The map
`valuationSubringToSpectralIntegers` is induced by the number-field embedding
and takes values in the spectral integers because the spectral norm extends
the norm of the completion.

Suppose a geometric point over the algebraic closure of the completion
factors through a finite extension and the abelian scheme pulled back to
that finite point has potential good reduction.
`hasFiniteLocalGoodReduction_of_potentialGoodReduction` gives a finite local
good model compatible with the original geometric point.

The proof extends the given field embedding to the fraction field of a
potential good-reduction model. The ring of the model identifies with the
spectral integers of this larger field. Restricting the field embedding yields
a local map into the integers of the algebraic closure. The residue field of
the model is finite by finiteness of the spectral integer ring over the
integers of the completion. The two composites to the algebraic closure agree
with the prescribed maps on the generic fibre and on the place localization.
Functoriality of pullback identifies the generic fibre with the abelian
scheme at the enlarged finite point.
