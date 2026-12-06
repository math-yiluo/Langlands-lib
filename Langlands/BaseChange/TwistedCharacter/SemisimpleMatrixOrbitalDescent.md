# Orbital descent at semisimple matrix norms

`exists_cyclicSliceOrbitalDescent_of_cyclicNorm` applies over a proper,
second-countable, totally disconnected, nontrivially normed field of
characteristic zero. The cyclic coefficient algebra is a field with its
Hausdorff topological-ring module topology. The ambient and centralizer unit
groups have Borel measurable structures. The supplied ambient Haar measure
is invariant under inversion and the supplied centralizer measure is Haar.

`HasCyclicSliceOrbitalDescent` specifies an open fixed-algebra slice at zero, a
clopen window around the rational norm coefficients, and one fixed-algebra test
that gives `SliceOrbitalComparison` throughout the slice over the window. For
an ambient Schwartz–Bruhat test, the theorem supplies those data at a point with
semisimple cyclic norm. The comparison
requires compatible measures with equal stabilizer pushforwards and additive
orbital integrability. The proof feeds `isSemisimple_twistedAdjoint_of_cyclicNorm`
into `exists_cyclicSliceOrbitalDescent`.

`exists_ordinarySliceOrbitalDescent` is the same construction at a semisimple
matrix over the base field. The fixed algebra of its ordinary adjoint is the
matrix centralizer algebra. In degree one the coefficient automorphism is the
identity and a cyclic norm equals the original matrix. The norm coefficients are
therefore its ordinary characteristic coefficients. These identities specialize
the cyclic comparison to the ordinary orbital functions and their stabilizers.

The module derives the matrix formulations from semisimple adjoint descent and
the cyclic norm power formula.
