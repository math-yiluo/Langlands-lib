# Comparison and finite indices of lattice-chain unit groups

This module collects consequences of the radical filtration and normalizer formula of
Bushnell–Kutzko (1993), §1.1. They supply the finite-index comparisons of unit groups used
with nested simple strata in (5.1.14)–(5.1.19) and (5.2.5)–(5.2.7).

- `LatticeChain.unitFiltration_one_finiteIndex_in_zero`: for units `g,h` of the order `𝔄`,
  their images in the finite additive quotient `𝔄/𝔓` agree exactly when `g⁻¹h ∈ U¹(𝔄)`.
  Thus the coset space injects into this quotient.
- `LatticeChain.unitFiltration_relIndex_one_ne_zero` applies the successive positive-depth
  index result `LatticeChain.unitFiltration_finiteIndex_in_one`.
- `LatticeChain.unitFiltration_relIndex_ne_zero_of_le_zero` multiplies the indices and then
  restricts to a subgroup of `U(𝔄)`.
- `LatticeChain.exists_unitFiltration_le`: a deep unit group of one chain lies in any
  positive-depth unit group of another. The endomorphism filtration steps are full lattices,
  so the comparison follows by first choosing a sufficiently deep radical step.
- `unitFiltration_zero_le_normalizer_unitFiltration`: the units of the order normalize each
  unit group, since they lie in the lattice-chain stabilizer.
