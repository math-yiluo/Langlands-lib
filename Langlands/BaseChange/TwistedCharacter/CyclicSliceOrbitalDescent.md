# Orbital descent near a semisimple cyclic norm

`SliceOrbitalComparison` expresses equality between the integral of a
specified ambient orbit function and the orbital integral of a test on an
associative algebra. It uses Borel measurable structures and quotient measures
compatible with the supplied group and stabilizer measures. Both stabilizer
measures are two-sided Haar, and the ambient stabilizer measure is regular.
Their pushforwards to the ambient group agree through the subgroup inclusion
and the specified homomorphism on the fixed-algebra units. The comparison
assumes integrability of the orbital integrand of every fixed-algebra
Schwartz–Bruhat test for the supplied slice quotient measure. It gives
integrability of the ambient orbit function and equality of the two integrals.

`exists_cyclicSliceOrbitalDescent` constructs one such fixed-algebra test
from an ambient Schwartz–Bruhat test over a cyclic field extension \(E/K\).
The base \(K\) is nontrivially normed, proper, second countable, totally
disconnected, and of characteristic zero. The coefficient field \(E\) carries
its Hausdorff topological-ring module topology. The ambient matrix unit group
and the slice unit group carry Borel measurable structures and left Haar
measures, with the ambient measure invariant under inversion. The slice algebra
is the fixed algebra of the adjoint automorphism at the base point \(\delta\),
which is assumed semisimple. For a unit \(u\) of this algebra, the comparison
is between the twisted orbital integral at \(u\delta\) and the additive orbital
integral at \(u-1\). It applies when \(u-1\) lies in the open slice and the norm
coefficients of \(u\delta\) lie in the specified clopen neighborhood of the
base parameter. Both parameter conditions hold for \(u=1\).

The proof takes the invariant submersion slice from
`exists_twistedSliceNeighborhood`. Adjoint semisimplicity gives semisimplicity
of the cyclic norm, so `exists_cyclicSliceTestRestriction` supplies one test
on the open saturation. Principal averaging gives the descended test through
`exists_twistedSliceOrbitalTransfer`. Right translation by \(\delta\)
intertwines the normalized twisted conjugation with the coefficient twist,
and preserves the stabilizer subgroup. Checking the orbit functions on
quotient representatives then gives the comparison with the ambient test.
