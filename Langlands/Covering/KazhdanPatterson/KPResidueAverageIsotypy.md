# Compact averages of smooth residues and the local action

`residue_isotypic_of_archimedeanFinite` specializes the criterion in
`KPCompactAverageIsotypy` to the exceptional residue in positive matrix size.
It uses the common meromorphic domain, agreement with the Eisenstein series
in the dominant chamber, meromorphic normalizing factors and the specified
pointwise residue limits. The acting group maps continuously to the cover,
projects trivially at infinity and commutes with the preimage of the standard
compact at infinity. For an admissible irreducible type, isotypy on the span
of the residues of archimedean compact-finite inducing sections implies
isotypy on the span for all smooth inducing sections.

Linearity (`IsKPExceptionalResidue.map_add_smul`) writes each vector in either
span as a single residue. Finite translation preserves the two section spaces
and commutes with taking residues. Pulling the finite level of the inducing
section back along the continuous group map gives a neighborhood of the
identity fixing its residue.

The compact group used for averaging is the preimage of the compact group
at infinity. It is compact by properness of the cover projection, and we take
normalized Haar measure. As in `KPEisensteinConstantTermDetectionProof`,
the orbit span of a finite weight maps under evaluation as functions to a
finite-dimensional space containing its left translates. The compact kernel
average of the inducing section is therefore finite under the group at
infinity. `kpExceptionalResidueCompactAverage` shows that this average remains
an inducing section, gives continuity of the residue on compact orbits, and
identifies the residue of the average with the average of the residue.
These are exactly the averaging hypotheses of the criterion.
