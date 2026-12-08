# Ordered slope chambers in block Levi groups

`compactJacquetSlopeChamber B` consists of block diagonal elements whose
eigenvalues have one valuation in each block, with valuations strictly
increasing in the block order. The definition uses equal-slope cutoffs over
the base field. In a block of size \(s\) it tests the \(s\)-th power of the
block, rescaled by the inverse of a scalar with the block determinant's
valuation. Across blocks, cross-powers compare the valuations per
coordinate without selecting roots in the value group.

`mem_compactJacquetSlopeChamber_iff_diagonal` gives the spectral criterion
in any valuation-compatible block diagonalization. Equal valuations in
a block make the valuation of its determinant the corresponding power
of the common valuation. Conversely, equality of positive powers
implies equality of valuations. Comparing the cross-powers yields the
strict inequalities.

Over a nonarchimedean local field \(F\) with its valuation-induced topology,
the chamber is open in the product Levi. The proof fixes the rescaling
witnesses at a point and takes the product of the associated open equal-slope
sets. In this setting `compactJacquetSlopeCover` uses
`Jacquet.exists_slope_conjugation` to put every regular semisimple element of
\(\mathrm{GL}_n(F)\) in one of these chambers by \(\mathrm{GL}_n(F)\)-conjugation.

The chamber is open in the entire Levi and can include matrices with repeated
eigenvalues. Its intersection with the inverse image of the ambient regular
semisimple locus gives Clozel's region \(M_c^+\) in its \(P_m=P\)
characterization for the upper block parabolic \(P\). Equal valuations
within a block give the compact condition on the Levi. The eigenvalues of
the adjoint action on the upper radical are ratios of earlier to later
eigenvalues, with absolute value strictly below one. This describes the
region used in the partition on p. 261 of Laurent Clozel,
*The fundamental lemma for stable base change* (1990), §2.1. The compact
condition and the \(P_m=P\) characterization appear on pp. 258–259.
