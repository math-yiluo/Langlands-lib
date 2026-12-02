# Uniform coefficients for dilated regular orbital Fourier distributions

Let \(F\) be a characteristic-zero nonarchimedean local field and \(A\)
a finite-dimensional semisimple \(F\)-algebra with its module topology.
Use Borel measurable structures on \(A\), its unit group and the centralizer
quotient. Fix a regular element \(x\in A\), Haar measures on the unit group and
the centralizer (right-invariant on the centralizer), and a compatible quotient
measure with absolutely convergent orbital integrals. These data define the
orbital distribution \(T_x\). Use a continuous nontrivial unitary additive
character of \(F\), a symmetric nondegenerate \(F\)-bilinear form on \(A\), and
additive Haar measure for the Fourier transform.

Let \(S\subset F\) be compact. For nonzero \(s\) in \(S\),
`normalizedDilatedOrbital` is the
pushforward of \(T_x\) by multiplication by \(s\), times the discriminant
weight \(|\eta(sx)|^{1/2}\). On the tests supported in any fixed compact set
\(K\), `ScaledOrbitalFourierExpansionStatement` expresses the Fourier
transforms of this family as finite linear combinations of members of the
transformed family, with a uniform bound for all coefficients.

Nonzero scalar multiplication preserves the stabilizer and regularity.
`dilateDistribution_mem_regularOrbitals` transports the Haar and quotient
measures along the stabilizer equality. The transported orbit integral
evaluates each test at \(s\) times the original orbit point. The normalized
distributions are therefore invariant and supported in the closure of the
saturation of the compact set \(\{sx:s\in S\}\).

For each fixed test, the bounds in `normalizedCartanOrbitalBound` apply on
the Cartan centralizing \(x\). The Cartan orbital point on the fixed quotient
scales by \(s\), so those bounds apply to the entire normalized family.
`exists_uniform_fourier_expansion` now supplies the finite expansion.

This specializes the bounded-coefficient argument in Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups*, AMS, 1999,
Lemma 7.11 and its application at the end of §7, printed pp. 46–47, to a
family of nonzero scalar multiples of one regular source.
