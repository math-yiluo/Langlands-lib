# The central split factor in a transformed decomposition

`HasCentralSplitPart` means that the split Lie algebra of the pair equals
the central split Lie subspace. Every other parabolic split part contains
this one. Every restricted root of the other pair vanishes on it, by
evaluating the commutator with a nonzero root vector. In particular the
regular element lies in every required closed chamber.

For a pair with full Levi and irreducible unitary coefficient, the normalized
induction at any exponent is irreducible. Indeed, the restriction to the
norm-one subgroup identifies with the pullback of the coefficient by the
full-Levi zero group equivalence. The Hilbert equivalence is evaluation at
the identity from `InducedCharacterFullLeviEvaluation`. Thus a closed
invariant subspace for the whole group is already trivial or the whole space
by restriction. In inner type, a central split part implies full Levi. For
unitary discrete series induction from such a cuspidal pair on full real
points, this gives the single-term decomposition at imaginary exponent.

In `hasCayleyDecomposition_of_centralSplitLimits`, suppose the outer pair is
cuspidal with central split part. Assume imaginary induction of a unitary
coefficient on full real points, and a finite orthogonal decomposition of
the inner induction into unitary fine limits. By `InductionOrthogonalSum`
and `ParabolicLeviRestrictionInduction`, the sum lifts to the original
induction, retaining orthogonality and surjectivity. The full-Levi argument
proves each lift irreducible, so `CayleyDecompositionLift` applies without
any commutant dimension bound.

For the application to a single wall, `zeroLevi_range_eq_hull` first uses
the character-square equations in `centralizerRealReductive`. Each element
of the zero Levi hull lies in the ambient hull, so it comes from a group
element. Those equations put the element in the zero Levi. If the latter
is topologically connected then so is its hull. The polynomial density
condition is then automatic.

Consequently `hasCayleyDecomposition_of_centralSplitWall` only assumes full
real points for the ambient group, topological connectedness of the outer
zero Levi, a unitary irreducible discrete series coefficient, an imaginary
exponent vanishing on the inner split part, and the inner single-wall
prescription of `CayleyWallDecomposition`. The compact Cartan obtained from
the wall gives outer cuspidality. The two fine limits above the wall yield
the transformed decomposition with the central exponent retained.
