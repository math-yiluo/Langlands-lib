# Norm quotient coordinates for the centralizer torus

The determinant norm gives a quotient description of the first cohomology of
the centralizer torus. The module constructs the coordinates over the ground
field, a completion, and the adèles, and compares them with the idèle
obstruction quotient. These constructions give the arithmetic behind the
localization and obstruction in Clozel, *Duke Mathematical Journal* **61**
(1990), §6.2, pp. 285–287.

The finite Galois cover used for field coefficients is the splitting field of
the minimal polynomial of a primitive element of the separable extension
\(M/k\), after extending coefficients. The pushout decomposition makes the
determinant norm surjective over that cover. The boundary equivalence then
identifies first cohomology with the units of the fixed algebra modulo the
determinant norm and scalar units.

At the ground field the tensor products identify with the corresponding
fields. Over the adèles, the number-field adèle tensor equivalences identify
the determinant norm with the idèle norm. Their compatibility with scalar
extension identifies localization with the principal idèle map. Projection to
a finite completion gives `similitudeFiniteIdeleCoordinate` on representatives.

The map `normObstructionQuotient` divides the adelic quotient by the image of
the principal idèles. Its kernel is the image of localization. Consequently
`localizationFibre_count` identifies the fibre above an adelic quotient class
with a finite set of cardinality equal to the localization kernel when the
obstruction vanishes, and with an empty set otherwise.
