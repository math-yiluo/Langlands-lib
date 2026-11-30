# Local trace equality from the cyclic cuspidal fibre theorem

`weakBaseChangeFiberNormTraceReduction` proves
`WeakBaseChangeFiberNormTraceReductionStatement`. It extracts the two upper systems and the two
lower systems from the weak-base-change witnesses. The upper systems are attached to the same
cuspidal class, so `HasSpectralSystem.eigenvalues_eq` identifies their spectra where both are
defined. The proof transports one weak comparison along the resulting equality of Euler
polynomials, giving two weak comparisons with the same upper system.

The cyclic-algebra hypothesis supplies the Galois structure and the cyclic automorphism group.
`CyclicCuspidalFiberStatement.of_common_weakBaseChange` applies the fibre theorem to the equality
of cofinite residue-degree powers given by the two weak comparisons. It gives a norm-trivial
Hecke character and an isomorphism-class twist relation, which
`isFiniteOrderDeterminantTwist_isoClass_iff` turns into a relation of the given realizations. The proof applies
`distribution_eq_of_normTrivialDeterminantTwist` to the supplied presentations
with the original Haar measure and support hypothesis. This compares the two integrated traces
with identical normalization, at every finite place covered by the trace statement.

The argument follows the use of Chapter 3, Theorem 3.1, in Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §6.3(b), printed p. 57.
