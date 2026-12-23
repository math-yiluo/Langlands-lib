# Positive stabilizer masses on Levi faces

The coefficient `LocalLieFamily.positiveCoeff` is the mass, converted to a complex number via `toNNReal`, of the elements of a stabilizer whose successive powers of residue characteristic exponent converge to the identity. The module proves that the coefficients of standard local families agree under `LocalLieFamily.FaceIso`. It uses the face stabilizer and Haar measure comparisons in `LocalFaceStandard` and `StandardLieChart`.

For a topological group $G$ and natural $p$, `powerLimitSet` consists of $g$ with $g^{p^n}\to 1$. A topological group isomorphism carries these sets to one another by preservation of powers, the identity and convergence in both directions. Being a measurable embedding for the Borel structures, it also identifies their masses for measures related by pushforward. This proves `powerLimitSet_mass` without any measurability assumption on the sets.

There are two applications, with $p$ the residue characteristic.

* The comparison for the Levi cell identifies its stabilizer with the ambient stabilizer by inclusion. Its stabilizer measure pushes forward to the original measure by `CellRow.Comparison.map_stabilizer`. Transporting the orbit measure along the equality of Lie representatives leaves the mass unchanged. This proves `face_positive_mass` for the quotient measures obtained by descent.
* For a standard chart the group isomorphism followed by conjugation by the correcting element restricts to an isomorphism on stabilizers. When both measures are standard, the isomorphism preserves the normalization giving mass one to a largest compact subgroup. Uniqueness gives the required pushforward, hence `StandardChart.positive_mass` under the stated separation and countability hypotheses.

Since standard normalization passes to Levi faces, applying the second calculation to the face chart and composing with the first gives `FaceIso.positiveCoeff_eq`. In particular `InducedBlocks.ClassModel.matchOfPositive` constructs a match for retained blocks satisfying `UsesPositive` from the geometric identification, preservation of the base Levi, and equality of the restricted character coordinates. No additional comparison of rational class coefficients is required.
