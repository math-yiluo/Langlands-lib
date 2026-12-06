# Compactly supported auxiliary matching tests for cyclic induction

`CyclicInductionAuxiliaryCompactMatchingStatement` concerns a cyclic
unramified extension \(E/F\) of \(p\)-adic fields of degree \(d\) and
the restriction embedding of \(\mathrm{GL}_m(E)\) into
\(\mathrm{GL}_{md}(F)\) for \(m>0\). For a norm-kernel character and
the chosen transfer data, arbitrary Haar measures on the two groups
admit a matching pair of Schwartz–Bruhat tests with vanishing constant
terms. The ambient test is supported on the regular elliptic locus
and the inducing test is supported where its restriction image is
regular elliptic. At one such image the inducing orbital integral
is nonzero for compatible centralizer and quotient measures.

`cyclicInductionAuxiliaryCompactMatching` first takes the auxiliary
pair of Henniart and Herb, *Automorphic Induction for GL(n) (over Local
Nonarchimedean Fields)*, Theorem 7.9 (printed p. 172), as proved by
`cyclicInductionAuxiliaryMatching`. It uses the trivial input character on
the common scalar subgroup. If \(\gamma\) has nonzero inducing orbital
integral, the two tests are then restricted to the determinant-order
slices through \(\gamma\) and its restriction image. In the unramified
extension the order of the norm of the determinant is \(d\) times the
order of the determinant. Thus the restrictions multiply the two
orbital integrals by the same indicator, which is constant on each
conjugacy class and equals one at the chosen point.

For the support and constant terms, each auxiliary test is a finite
linear combination of smooth-dual supercuspidal coefficients. The
smooth contragredient and bidual evaluation express each coefficient as
an inverse coefficient of a supercuspidal representation.
`hasCompactSupport_levelSet_coeff` gives compact support on a single
determinant-order slice. To prove vanishing of the constant terms, the
proof translates that slice to order zero in a cut-off coefficient
covered by `hasVanishingConstantTerms_cutoff`. Restricting to the slice
preserves the vanishing because the determinant is constant on each
two-sided translate of a unipotent radical. Linearity gives both
properties for the resulting tests.
