# Semisimple orbital vanishing from regular vanishing

The theorem `semisimpleOrbitalIntegral_eq_zero_of_regular_on_clopen` applies
Harish-Chandra's regular orbital density theorem on a finite-dimensional
semisimple algebra \(A\). Let \(s\) be a semisimple unit and \(V\) an invariant
clopen neighbourhood of \(s\) in \(A\). Suppose a Schwartz–Bruhat function on
the unit group has zero orbital integrals at all regular units in \(V\) for the
compatible measures in the theorem.

Extend the function by zero to \(A\) and multiply by the indicator of \(V\).
On each regular orbit of an invertible element in \(V\), the resulting orbital
integral is the original group orbital integral. Both descriptions use the
same conjugated element and the same quotient after identifying the ordinary
centralizer of a unit with its stabilizer in \(A\). On the remaining regular
orbits the resulting integrand is zero. The orbit of \(s\) in \(A\) is closed
because \(s\) satisfies a separable polynomial. This gives convergence for the
orbital distribution of \(s\), and right invariance of the quotient measure
gives conjugation invariance. Density therefore makes this distribution zero
on the cut-off test function. Its value is the orbital integral of the
original function at \(s\).

For general linear groups,
`generalLinear_semisimpleOrbitalIntegral_eq_zero_of_regular_nonNorm` takes the
clopen neighbourhood from `exists_clopen_neighborhood_regular_nonNorm`.
Lie algebra regularity implies regular semisimplicity of a matrix unit.
Over the algebraic closure, a split matrix presentation of a regular element
has distinct diagonal entries. Evaluating the original characteristic
polynomial in those coordinates exhibits as many distinct roots as its
degree. Quotient measure uniqueness up to scalar lets the given regular
vanishing use a fixed ambient Haar normalization.

This is the passage from regular to semisimple orbital vanishing in Arthur
and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter I, Lemma 3.6, p. 26. The proof here uses an invariant
cutoff and regular orbital density.
