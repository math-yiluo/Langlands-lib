# Reduction of a period-one order in an adapted basis

Let `L` and `M` be lattice chains over the integer ring of a nonarchimedean local field.
Assume `M` has period one and shares its zeroth lattice with `L`. Bases of the layers of
`L`, a uniformizer, and a numbering of the adapted basis by `Fin (m + 1)` are supplied.

The zeroth and first lattices of `M` are the zeroth and period lattices of `L`.
In the adapted basis they consist of vectors with integral coefficients and vectors with
coefficients in the maximal ideal, respectively. By periodicity of `M`, an endomorphism
preserves its chain or lowers it by one step exactly when its columns satisfy the
corresponding condition. `maximalUnitCoordinates` therefore identifies the unit group
of the order of `M` with the integral matrix group.

`maximalReduction` is entrywise reduction in these coordinates. It is surjective and its
kernel is the first congruence subgroup of `M` (`maximalReduction_surjective` and
`maximalReduction_ker`). If the numbering lists the layer blocks in reverse chain order,
the inverse image of their standard parabolic is the unit group of the order of `L`
(`maximalReduction_mem_parabolic_iff`).

For a unit of the period-one order, `maximalReduction_det` identifies the
determinant after reduction with the residue of its integral determinant.
This follows by applying the residue homomorphism to the determinant of its
matrix in the adapted basis.

If a second fine chain has the same zeroth lattice, its adapted basis yields a
maximal reduction conjugate to the first one (`maximalReduction_conjugate`). The
change of basis preserves the zeroth lattice and so belongs to the period-one
unit group. Its reduction gives the conjugating element in the finite general
linear group.

The matrix description uses the order, radical and basis descriptions in Bushnell and
Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993), §1.1, printed
pp. 19–24 (PDF pp. 31–36). Applied over the centralizer field, this is the period-one
case of the finite reduction used in the proof of (8.3.5), printed p. 296 (PDF p. 308).
