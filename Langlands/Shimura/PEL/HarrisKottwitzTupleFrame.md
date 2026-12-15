# Integral virtual frames of Harris tuples

`CrystalPeriod.TupleFrame` records a point over the Frobenius extension satisfying the virtual frame comparison for the given tuple and period endomorphism. It also retains a linear equivalence from the regular representation to the fixed dual. This equivalence intertwines multiplication on the left with pullback on functionals and identifies `virtualPhi` with dual Frobenius. The reference lattice consists precisely of the vectors whose functionals take integral values on the original Witt module.

`tupleFrame` assumes the local charts, hyperspecial level, unramifiedness, compatible residue map, residue field algebraic over the prime field and an alternating Weil frame. The period endomorphism must commute with the action and have the specified virtual multiplier. One supplies a positive period, a Witt basis satisfying the period equation, and an embedding of the period field with its base, Frobenius, fixed field and integral intersection properties.

The construction uses `normalizedPeriodForm` to obtain the descended form and its one-step factor. `tupleIsometry` gives the integral coordinates. Transport of dual Frobenius gives the local point, and `PeriodIsometry.isVirtualFrame` gives its comparison by spanning with the period basis. The Frobenius identity follows by `frame_phi` and the integral criterion by `mem_crystalLattice`.
