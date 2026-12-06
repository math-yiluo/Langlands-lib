# Tame orthogonality for the Kazhdan–Patterson inducing torus

`kp_tame_diagonal_maximal_isotropic` proves Kazhdan–Patterson
Proposition 0.3.1 for the tame subgroups used in §I.1. Fix a
nonarchimedean local field \(F\) containing a primitive \(n\)-th root of
unity, with \(n>0\) nonzero in the residue field. Let \(H\) be the
arithmetic Hilbert symbol or its inverse, and \(c\) an integer. Write
\(U\) for the integral units, \(m=r-1+2rc\), and \(e=n/\gcd(n,m)\). The
two subgroups of \(F^\times\) are \(\Gamma_1=U(F^\times)^n\) and
\(\Gamma_2=U(F^\times)^e\). `kpTameDiagonalSubgroup n r c` is the
subgroup `scalarPiSubgroup Γ₁ Γ₂` of diagonal tuples
\((\delta t_i)_i\) with \(\delta\in\Gamma_2\) and \(t_i\in\Gamma_1\).
`kpTameInducingSubgroup_eq_comap` records, by definition, that the tame
inducing subgroup `kpTameInducingSubgroup` of the covered torus is its
preimage under the torus coordinates. The theorem states that
`kpTameDiagonalSubgroup n r c` is maximal among the subgroups isotropic
for the Kazhdan–Patterson torus commutator.

`mem_kpTameDiagonalSubgroup_iff_order` gives the equivalent order test
for this subgroup. The diagonal orders must all be congruent to some
integer \(k\) modulo \(n\), with \(mk\) divisible by \(n\). In one
direction \(k\) is the order of \(\delta\). In the other direction the
\(k\)-th power of a uniformizer supplies \(\delta\).

## Proof

An element lies in \(U(F^\times)^d\) precisely when its normalized order
is divisible by \(d\). The proof removes a power of a uniformizer to
obtain an integral unit. The tame Hilbert test for integral units,
`LocalTorusCover.hilbertPairing_unit_iff`, then gives the first
orthogonality condition of Proposition 0.3.1: an element pairs trivially
with \(\Gamma_1\) exactly when it lies in \(\Gamma_1\). Pairing with an
\(n\)-th power is trivial, so the test on units is also the test on
\(\Gamma_1\).

The first test for \(\Gamma_2\) asks that the \(m\)-th power of the
element lie in \(\Gamma_1\). By Bézout's identity this means its order is
divisible by \(e\). For such an element the \(m\)-th power of the pairing
with a member of \(\Gamma_2\) is already one, by decomposing the second
argument into an integral unit and an \(e\)-th power and using
\(n\mid me\). The second test, with exponent \(rm\), follows. Both tests
range over the ambient group in the outer argument. The interchange law
of the Hilbert symbol, `KTheory.hilbertNormResidue_mul_swap`, supplies
the skew symmetry required by the commutator criterion
`maximal_isTorusIsotropic_scalarPiSubgroup`, which then gives maximal
isotropy.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
59 (1984), Proposition 0.3.1, pp. 55–56 (PDF pp. 22–23), and the tame
subgroups of §I.1, p. 59 (PDF p. 26).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
