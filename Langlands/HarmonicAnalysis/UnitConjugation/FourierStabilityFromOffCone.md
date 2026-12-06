# Fourier stability in the dimension induction

Let \(A\) be a noncommutative finite-dimensional semisimple algebra
over a characteristic-zero nonarchimedean local field \(F\). Assume
regular orbital density for all strictly smaller semisimple
\(F\)-algebras. Given local summability of Fourier-transformed regular
orbital distributions and the off-cone density step,
`fourierStabilityFromOffCone` proves that Fourier transform for every
invariant pairing preserves regular orbital vanishing on \(A\).

Write \(p_V\) for projection onto the trace-orthogonal complement of
the center. The polynomial \(q(X)=\operatorname{tr}(L_{p_V(X)^2})\)
is conjugation invariant and vanishes on every central translate of
a nilpotent element. Polarization and nondegeneracy of the trace
pairing on the complement show that \(q\) is nonzero. Its zero set
is therefore null for additive Haar measure. For \(0<|t|<1\), the
invariant clopen sets \(\{X:|q(X)|>|t|^n\}\) increase to the nonzero
locus of \(q\). Cutting a test off on these sets preserves regular
orbital vanishing and produces tests annihilated by all invariant
distributions, by off-cone density. A locally integrable representative
allows passage to the limit by dominated convergence.
`annihilates_of_locallyIntegrable_of_offCentralNilpotent` implements this
argument for any test predicate stable under the invariant cutoffs and
any locally integrable distribution satisfying the off-cone vanishing.

The Fourier transform of a regular orbital distribution is
conjugation invariant because the invariant pairing and additive
Haar measure are preserved by conjugation. The covariance lemma in
`CompactConjugationFourier` gives forward pullback by applying it to the
inverse unit. Apply the cutoff argument
to its locally integrable representative to obtain the claimed
Fourier stability at the current dimension.

This uses the local summability part of Harish-Chandra's Theorem 1.1
and the off-cone descent of Corollary 3.10 in *Admissible invariant
distributions on reductive p-adic groups* (AMS, 1999). The cutoff
argument obtains the Fourier stability needed in the dimension
induction for Theorem 3.1, corresponding to the Fourier half of
Lemma 3.16.
