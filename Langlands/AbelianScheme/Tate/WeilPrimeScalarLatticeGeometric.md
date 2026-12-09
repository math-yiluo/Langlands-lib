# The self-dual prime Tate lattice in scalar Weil coordinates, in every characteristic

This module repeats the scalar Weil form of
`Langlands.AbelianScheme.Tate.WeilPrimeScalarLattice` at geometric points of arbitrary
characteristic. Let \(X/S\) be an abelian scheme with a dual witness \(W\), let \(p\) be a prime
and let \(s:\operatorname{Spec}\Omega\to S\) be a geometric point with \(\Omega\) algebraically
closed and \(p\ne 0\) in \(\Omega\).

- `TateTwist.geometricPrimeTwistTrivializationOfNeZero p Ω hp` is an integral trivialization
  \(\mathbb Z_p\cong\mathbb Z_p(1)\) of the prime twist on the global sections of
  \(\operatorname{Spec}\Omega\). Like `TateTwist.geometricPrimeTwistTrivialization` it is a
  choice provided by the rank-one theorem `integralRankOne`, which needs only
  \(p\ne 0\) in \(\Omega\) and not characteristic zero.
- `geometricPrimeWeilFormOfNeZero P W compatibility p s hp μ` is the \(\mathbb Q_p\)-bilinear
  form on \(V_pX_s\) given by the Weil pairing along an actual homomorphism
  \(\mu : X\to X^\vee\), read through that trivialization (`primeScalarWeilForm`).
- `geometricPrimeWeilFormOfNeZero_properties`: if \(\mu\) is a polarization whose image in
  the prime-to-\(p\) localized homomorphisms is a prime-to-\(p\) quasi-isogeny, the form is
  alternating and nondegenerate, and \(T_pX_s\) is self-dual for it: a vector lies in
  \(T_pX_s\) exactly when it pairs into \(\mathbb Z_p\) with all of \(T_pX_s\).

The proof is that of `geometricPrimeWeilForm_properties`. Alternation is
`primeRationalWeilAlongPolarization_isAlt`. Nondegeneracy is
`primeRationalPolarizationWeilNondegeneracy`, which already requires only \(p\ne 0\) in
\(\Omega\). Self-duality is
`primeRationalWeilAlongHom0BilinearMap_selfDual_of_homP_of_ne_zero` from
`Langlands.AbelianScheme.Tate.WeilPrimeIntegralPerfectnessGeometric` instead of the
characteristic-zero version. Self-duality against the integral image then follows from
alternation.

These statements are the input for comparing the Tate modules of a polarized abelian scheme in
positive characteristic with a self-dual lattice at an auxiliary prime \(p\) different from
the characteristic.
