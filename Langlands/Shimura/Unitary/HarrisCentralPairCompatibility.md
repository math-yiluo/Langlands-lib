# Compatibility and central projections of the Harris pairs

`harrisPair_isCompatible` and `harrisUnitaryStabilizerPair_isCompatible`
verify the compatibility laws for the actual Harris similitude and norm-one
pairs over a finite index set. The laws are the real-form, tangent and
adjoint conditions recorded by `HarishChandraPair.IsCompatible`. The adjoint
conditions follow the pair convention in Knapp–Vogan, *Cohomological Induction
and Unitary Representations* (1995), (1.64), printed p. 67. The Harris
stabilizer includes the split scalar group.

For the similitude pair, write a Lie vector as \((c,X)\) and a group element as
\((A,\nu)\). Differentiating \(A\sigma(A)=\nu\,1\) at the identity gives the
real-form condition \(X+\sigma(X)=c\,1\) with \(c\) real. Differentiating
commutation with the signature matrix at the distinguished place gives the
stabilizer Lie algebra condition. The proof passes from entry derivatives to
matrix derivatives by the linear equivalence with a finite product of entries.
The identity \(A^{-1}=\nu^{-1}\sigma(A)\) gives the derivative of the inverse.
The product rule then identifies the differential of the adjoint action with
the commutator. Finiteness of the index set allows the derivative to be
composed with every complex linear functional on the full Lie algebra.

The real form is the fixed space of Harris Lie conjugation. This conjugation
preserves the stabilizer Lie algebra, so the real and imaginary parts with
respect to it span that Lie algebra over \(\mathbb C\). The real parts are
realized by the curves of `HarrisTangentCurves`. Their exponentials commute
with the signature matrix and hence belong to the stabilizer.

For \(n>0\), the multiplier on the stabilizer is positive. Its positive
square root gives the scalar in the factorization of \(k\) as a central scalar
times the inclusion of its norm-one projection. On Lie algebras the
corresponding identity is
\[
  \iota_L p_L(c,X) + \frac{c}{2}(2,1) = (c,X).
\]
The generator \((2,1)\) lies in the stabilizer Lie algebra. The Lie projection
carries the real form and stabilizer Lie algebra into their norm-one
counterparts and intertwines the adjoint actions through the compact
projection. The square-root character has tangent derivative \(c/2\).
Differentiating normalization by its inverse shows that projected tangent
curves have tangent vector \(p_L(c,X)\).

The norm-one inclusion identifies its real-form condition with the
similitude real-form condition at multiplier coordinate zero. Its tangent
curves become similitude tangent curves with constant multiplier. These
inclusions transfer the closure, conjugation and adjoint derivative laws.
Applying the Lie projection to the two spanning results transfers the
real-form span and tangent span to the norm-one pair.
