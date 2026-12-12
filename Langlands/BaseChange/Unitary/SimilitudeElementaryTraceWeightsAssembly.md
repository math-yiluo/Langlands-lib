# Elementary trace weights from matrix root coordinates

`SimilitudeModel.elementaryTraceWeights_of_exists` proves the elementary trace weight formula for a similitude model of size $r+1$ with $2$ invertible, assuming the existence of matrix root data with the prescribed residue cardinality for the group and for each standard Levi. For every such datum the formula applies to all subquotients of the corresponding unramified principal series. The existence hypotheses are separate from the calculation.

This is the matrix application of the Jacquet module argument for Labesse, Duke Math. J. 61 (1990), Proposition 7. Both applications of `BorelData.elementaryTraceWeights_of` use the following inputs.

* Commutativity of the diagonal torus makes each torus element central there. The Jacquet filtration and the exhaustion of the unipotent radical by compact subgroups give the Weyl labels for subquotients.
* Iwasawa decomposition gives compactness of the left quotient by the Borel. The projection from the semidirect decomposition equals the Borel projection. Its continuity therefore gives admissibility by `PrincipalSeriesAdmissibility`.
* `SimilitudeRootDataLevels` supplies elementary levels at regular points. The matrix group is totally disconnected by its embedding into the matrix units over local fields, so `Jacquet.elementaryTraceStatement` applies with the Haar measure normalized at the level.
* `SimilitudeElementaryDensity` identifies the product of the trace density and the half modulus with the factor multiplying the Weyl sum.
