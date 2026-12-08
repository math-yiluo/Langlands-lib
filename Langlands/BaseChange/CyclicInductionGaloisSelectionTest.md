# Galois averaging of a discrete-series selection test

Henniart and Herb use a pseudo-coefficient at the distinguished place to select a
discrete series in their globalization argument (§§8.3–8.7).

Let \(E/F\) be a cyclic extension of nonarchimedean local fields of
characteristic zero, with generator \(\sigma\), degree \(d\) and upper rank
\(m=r+1\). Fix the transfer data consisting of an \(F\)-basis \(b\) of \(E\), a
character \(\kappa\) of \(F^\times\) with kernel the norm subgroup, and
\(e_0\ne0\) with \(\sigma(e_0)=(-1)^{m(d-1)}e_0\). Fix a Haar measure \(\mu\)
on \(\mathrm{GL}_m(E)\) and an admissible unitarizable reference representation
\(\tau\) that is generic for a nontrivial continuous unitary additive character.
Assume the Schwartz–Bruhat test \(\phi\) is supported on \(|\det|=1\), has
nonzero trace on \(\tau\), and has zero orbital integrals on every regular
nonelliptic class for every compatible choice of centralizer and quotient
measures. In both the reference and the comparison carrier universes, assume
that a nonzero trace on \(\phi\) for an admissible generic unitarizable
representation implies equivalence to a unitary unramified determinant
twist of \(\tau\).

`cyclicInductionGaloisSelectionTest` sums the pullbacks of the selector over the
Galois group. Reindexing this sum gives invariance, and the determinant-unit
slice is preserved by each automorphism. The trace on an admissible generic
unitarizable representation is the sum of its conjugate traces on \(\phi\).
These conjugates are again admissible, generic and unitarizable. If the sum
is nonzero, at least one of the conjugates is equivalent to a unitary
unramified determinant twist of \(\tau\). On \(\tau\), each nonzero term
equals the original trace because the unramified twist is trivial on the
determinant slice. The identity term contributes this value, so the sum
is its nonzero integral multiple.

Compatible orbital measures transport under each automorphism, which also
preserves regularity and nonellipticity. The input vanishing makes every
transported orbital integral zero on such a class. This vanishing and Galois
invariance give the transfer condition of Henniart–Herb, Theorem 3.8(ii),
via `isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic`. The
nonzero trace and `traceVanishingOfOrbitalIntegrals` give a nonzero regular
orbital integral, necessarily at an elliptic element.
`ordinaryOrbitalRegularNeighborhood` extends nonvanishing to a neighborhood
for every compatible choice of ambient Haar, centralizer Haar and quotient
measures. Intersecting with the locus of elliptic elements that are regular
under restriction of scalars gives a nonempty open set by
`CyclicInductionRegularDensity` (Henniart–Herb, §8.12).

Reference. Guy Henniart and Rebecca Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, Duke Mathematical Journal 78 (1995),
131–192.
