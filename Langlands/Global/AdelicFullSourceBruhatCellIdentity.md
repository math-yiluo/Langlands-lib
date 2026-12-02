# The relative Eisenstein series of a full-source Bruhat cell

`StandardBruhatConstantTermData.fullSourceSummand_eq` identifies the weighted sum of
the Bruhat summands of the inducing forms at a fixed full-source cell with the
relative Eisenstein series of a finite coefficient expansion. The cell has source
\(P_I\) and target intersection \(P_L\) inside \(P_Q\). The coefficient expansion
uses a rational Weyl conjugation with the same chamber transport as the cell and
holds pointwise at the chosen parameter \(\lambda\).

`fullSourceIntertwiningValue_eq_twist` expresses each raw cell integral as a
parameter twist of the normalized intertwining operator for the cell lift. Its
source constant term fixes the inducing form by invariance under the source
quotient subgroup. The proof compares the two target Levi retractions using
`weylParameter_retraction_eq`. Equality of the chamber images gives equality of
the Weyl parameter maps. Then `intertwiningOperator_eq_of_weylParameter_eq` identifies
the normalized operators on the inducing forms. This puts every raw cell integral
in the coefficient expansion with the single twist at the transported parameter
\(\mu\). [Full-source intertwining values](AdelicFullSourceBruhatLeviRestriction.md)

The twist multiplies each term by the same function of the adelic argument, so the
twisted expansion holds at each rational coset representative times that argument.
The proof takes the sum over the target cosets and commutes each finite linear
combination with the infinite sum by `Summable.tsum_finsetSum`. On the inducing
side, the input gives summability of the cell’s intertwining values for each form.
On the coefficient side, it gives summability of the relative series and its
equality with the prescribed function. The proof uses the nested Levi presentation
`(b.piece x).target`, so both sums use the same cosets.

`exists_intrinsicRegular_weylParameter` transfers a prescribed intrinsic regularity
threshold for \(P_L\cap M_Q\) to a threshold in the standard source presentation.
It applies `transferRegularity` to the canonical transported parameter of the cell.
The real parts of the two transports agree by `standardBruhatParameter` and
injectivity of the chamber embedding. Taking real parts commutes with the intrinsic
restriction, so the intrinsic regularity inequalities agree.
[Regularity transfer](AdelicRelativeBruhatRegularPatch.md)

`exists_threshold_fullSourceSummand_eq` applies the fixed-parameter identity on a
common regular region. `standardBruhatConstantTerm` supplies the cell summability
threshold for each automorphic inducing form. Regularity transfer supplies a
source threshold for each relative-series agreement. The proof uses
`exists_isRegularParameter_of_coroot_lt` to express these thresholds in the common
simple-coroot inequalities. It bounds both finite families of thresholds and takes
their maximum with the threshold of the coefficient expansion.
[Standard Bruhat constant term](AdelicStandardBruhatConstantTerm.md)

This is the cell identity used to compare the finite family expansion with the
full-source contribution in Lapid (2011), §6, (12), printed p. 322
(volume PDF p. 331). [Main-part identification](AdelicEisensteinPartsBruhatIdentificationStatement.md)
