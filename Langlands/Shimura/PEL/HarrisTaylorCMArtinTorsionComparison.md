# Artin comparison on the Harris CM torsion coefficient diagrams

For \(\phi:\bar F\to\mathbf C\), consider the complex base change of
the geometric level \(\bar X_U\). Its structure map stays smooth and
proper by base change. `cmHarrisComplexEtaleCoefficientSystem` pulls
the coefficient diagram on \(\bar X_U\) back to its complex base change.
The stages remain finite locally constant by
`IsFiniteLocallyConstantEtaleSheaf.inverseImage`.

`cmHarrisComplexTopologicalCoefficientSystem` applies the classical
inverse image `ArtinComparison.inverseImage` to this whole diagram.
Its target is the category of \(R\)-module sheaves on the ordinary
opens of the complex point space.

Assuming `ArtinCohomologyComparisonStatement`,
`cmHarrisGeometricToTopologicalTorsionCohomologyIso` identifies
\[
r\longmapsto H^i(\bar X_U,W_r)
\quad\text{and}\quad
r\longmapsto H^i\bigl(X_{U,\mathbf C}(\mathbf C),\varepsilon^*p^*W_r\bigr)
\]
as diagrams of \(R\)-modules. It first applies the natural étale
base-change isomorphism `cmHarrisComplexTorsionCohomologyIso`.
The finite local constancy proof lifts the complex coefficient
diagram to the full category in the Artin comparison statement.
Whiskering the Artin isomorphism with this lift supplies the
second isomorphism, with all coefficient reduction maps respected.

This is the application of global Artin comparison to the coefficient
system of the Harris CM tower. The source of that comparison is SGA 4,
Tome 3, Exposé XI, Théorème 4.4(iii), printed pp. 74–75, with the
relative version in Exposé XVI, Théorème 4.1.
