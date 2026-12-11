# Smooth lifts of compact Haar \(L^2\) operators

`RealReductiveGroup.coverCompactL2LeftWords` records the Haar \(L^2\) classes
of the compact left word derivatives. Taking the \(L^2\) class commutes with
left differentiation on smooth functions. A bounded operator commuting with
the compact left regular action carries a left derivative family to another
such family.

`RealReductiveGroup.coverCompactL2SmoothMap` applies the operator to those
classes and takes the continuous representative of the resulting empty word.
The lift of a left-translation intertwiner sends smooth functions to smooth
functions and represents the operator on their Haar \(L^2\) classes. Each
left word of the output is obtained by the corresponding continuous linear
representative operator on the product of the transformed word classes.

For Hilbert-valued functions, `commute_starProjection_compactLeftRegular`
shows that the orthogonal projection onto a left-invariant subspace commutes
with the regular action whenever the subspace admits an orthogonal
projection. Left translations carry the subspace into itself. Their
unitarity and the invariance under inverse translations carry the orthogonal
complement into itself.
