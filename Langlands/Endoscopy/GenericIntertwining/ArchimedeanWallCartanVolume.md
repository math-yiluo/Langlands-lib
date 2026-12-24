# Opposite exponential volumes

To compare the two quotient measures in the adjointness argument for AGIKMS Appendix A.6 we need to keep the volume conventions on the two radicals compatible. This module computes their relation when they are specified in exponential coordinates as in `ArchimedeanWallExpVolume`.

The real linear equivalence `cartanLinear` acts by $X\mapsto-X^\dagger$ on the nilradical and `cartanBasis` is the image of the given basis under this map. The Cartan involution acts by $g\mapsto (g^\dagger)^{-1}$. Applying the faithful representation to the exponential and using compatibility with the involution gives $\theta(\exp X)=\exp(-X^\dagger)$. Expressing the latter in the transported basis proves `cartan_expChart` with exactly the original coordinates.

The map composition rule for measures now proves `map_expVolume_cartan`. For the inner radical of a wall, `Refines.reverse_expVolume` rewrites the reverse quotient measure as the ordinary quotient measure formed with this transported basis. Any common scalar on the exponential measures is preserved. This describes the relation for paired bases and does not identify a particular basis with a pinning.
