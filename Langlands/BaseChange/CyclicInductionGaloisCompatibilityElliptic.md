# Galois-invariant test functions with orbital integrals vanishing off the elliptic set

Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)*, §8.12
(printed p. 178), use test functions on \(H = \mathrm{GL}_m(E)\) obtained by averaging over the
Galois group of the cyclic extension \(E/F\), and Theorem 3.8 (ii) requires of a test function
\(f\) on \(H\) the transfer condition recorded in the Library as `IsKappaTransferCompatible`.
The Library's `isKappaTransferCompatible_of_entrywiseAut` (module
`Langlands.BaseChange.CyclicInductionGaloisCompatibility`) proves this condition for functions
invariant under the entrywise action of the generator \(\sigma\) that vanish at the elements
whose characteristic polynomial is reducible over \(E\). This module proves it under the weaker
hypothesis that the orbital integrals of \(f\) vanish at the regular semisimple elements that
are not elliptic (`OrbitalIntegralsVanishOffElliptic`, module
`Langlands.BaseChange.EllipticOrbitalIntegral`). This covers, for example, Galois averages of
functions whose orbital integrals vanish off the elliptic set without the functions vanishing
there.

## Definitions and auxiliary result

- `irreducibleCharpolyPart f`: the function equal to \(f\) at the elements of
  \(\mathrm{GL}_m(E)\) whose characteristic polynomial is irreducible over \(E\), and to \(0\)
  elsewhere.
- `orbitalIntegral_irreducibleCharpolyPart`: at an element \(\gamma\) with irreducible
  characteristic polynomial, \(f\) and `irreducibleCharpolyPart f` have the same orbital
  integral (for every quotient measure), because the characteristic polynomial is constant on
  the conjugacy class (`charpoly_glConj`).

## Main theorem

`isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic` takes an infinite
nonarchimedean local field \(F\), a nonarchimedean local field \(E\) that is a
finite-dimensional \(F\)-algebra with its module topology, \(\sigma\) with
`IsCyclicAlgebra σ d`, \(m > 0\), a character \(\kappa\) of \(F^\times\) whose kernel is the
norm group of \(E\), an \(F\)-basis \(b\) of \(E\), \(e_0 \neq 0\) with
\(\sigma e_0 = (-1)^{m(d-1)} e_0\), Borel measurable structures on \(\mathrm{GL}_{md}(F)\) and
\(\mathrm{GL}_m(E)\), a Haar measure \(\mu_H\) on \(\mathrm{GL}_m(E)\), and a function \(f\) on
\(\mathrm{GL}_m(E)\) with \(f(\sigma(h)) = f(h)\) for all \(h\) (entrywise action
`entrywiseAut σ m`) and `OrbitalIntegralsVanishOffElliptic μH f`. It concludes
`IsKappaTransferCompatible b κ σ e₀ μH f`.

Proof. Let \(x \in \mathrm{GL}_{md}(F)\) and \(\gamma, \gamma'\) with
\(\iota(\gamma)\) regular semisimple and \(\iota(\gamma') = x^{-1}\iota(\gamma)x\), where
\(\iota\) is the restriction embedding along \(b\); then \(\iota(\gamma')\) is regular
semisimple too.

1. If the characteristic polynomial of \(\gamma\) is irreducible, then \(\gamma'\) is
   conjugate in \(\mathrm{GL}_m(E)\) to a Galois conjugate \(\sigma^e(\gamma)\)
   (`exists_conj_entrywiseAut_of_restriction_conj`), so its characteristic polynomial is
   irreducible as well (`charpoly_glConj`, `irreducible_charpoly_entrywiseAut_iff`). The
   function `irreducibleCharpolyPart f` is invariant under \(\sigma\) and vanishes at the
   elements with reducible characteristic polynomial, so
   `isKappaTransferCompatible_of_entrywiseAut` applies to it. Its orbital integrals at
   \(\gamma\) and \(\gamma'\) are those of \(f\), which gives the required identity for \(f\).
2. If the characteristic polynomial of \(\gamma\) is reducible, so is that of \(\gamma'\), by
   the same argument with \(\gamma\) and \(\gamma'\) exchanged. Both are regular semisimple in
   \(\mathrm{GL}_m(E)\) (`isRegularSemisimple_of_restrictionEmbedding`) and not elliptic, so
   both orbital integrals of \(f\) vanish by hypothesis and the identity holds as \(0 = 0\).

## Statement

`CyclicInductionGaloisCompatibilityEllipticStatement` (universe levels `u` of \(F\) and `v` of
\(E\)) quantifies the main theorem over all the data above.
`cyclicInductionGaloisCompatibilityElliptic` proves it by
`isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic`.
