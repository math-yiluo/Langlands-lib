# Geometric and local regularity

`kottwitzGeometricRegularityComparison` proves `KottwitzGeometricRegularityComparison` for every extension datum and base point. This is the matrix criterion for regularity used in the comparison with relative groups in Clozel (1990), §6.1, pp. 282–285.

For the forward implication, `separable_chart_of_isRegularSemisimple` chooses a geometric index over the given place and reflects separability along the field embedding. Its hypotheses allow all unramified charts. Conversely, `pointMatrices_baseGeometricPoints` identifies the geometric matrix with the image of the local matrix at the corresponding place. Characteristic polynomials commute with this map, and separability is preserved by it. This proves geometric regularity at every index.
