# Descent of the coroot samples

`embed` realizes a rational depth class in the geometric Lie quotient. Its kernel on the lattice agrees with that of `Chart.Coordinates.leading`, using `exists_lattice_of_mem_strict` and `lattice_add_le_strict` from `FacetModelImage`. The embedding intertwines the rational and geometric adjoint actions.

For $g$ fixing $v$ and $p$, lift each positive-slope sample of `FacetSlopeWeights` by applying the inverse adjoint action to the corresponding toral coroot, retaining the slope-zero part, applying the adjoint action, and retaining that root line. This representative has depth at least zero at $v$. The coordinate formulas in `FacetFixedGradeProof` and the coroot transport identity in `FacetSplitChartRelations` show that Galois transport permutes these representatives. The two positions ensure that slopes are invariant, and the rational adjoint action commutes with Galois transport.

The sum over increasing roots is therefore fixed. It descends by `GeometricLie.fixedEquiv` to a rational vector of the depth-zero lattice. The leading coefficient lies in `Iwahori.part` on `Iwahori.toward v p R`, since all other coordinates are zero. Projection of its geometric class onto each increasing root line recovers the corresponding sample. This is the simultaneous realization in `exists_data`.
