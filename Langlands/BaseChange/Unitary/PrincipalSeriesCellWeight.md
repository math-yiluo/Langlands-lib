# Weight of a section supported on one Bruhat cell

`SupportedOnCell` means that the image of the nonzero locus in the left quotient by the Borel subgroup $P$ lies in one $P$-orbit. Right translation by $P$ preserves this condition.

`SupportedOnCell.class_eq_zero` separates supports in the Jacquet module when the radical is a limit of compact subgroups. Suppose a section on a cell and a section off it have equal classes. The difference is a sum of relations from a single compact subgroup of the radical. Hence the two averages over that subgroup agree. As the averages are formed from translates preserving the respective supports, they vanish. The kernel description of averaging then implies that the original class is zero.

`SupportedOnCell.weight` derives the torus eigenvector equation under the Bruhat and modulus hypotheses of `exists_bruhatSupportFiltration`. At the step corresponding to the cell, the torus acts on the graded piece by the normalized inducing character with its unramified part Weyl translated. Subtracting this scalar times the original section from a torus translate gives a class in the preceding step, hence representable off the cell. The difference itself remains supported on the cell. Separation of supports proves that its class vanishes, independently of the position of the cell in the filtration.
