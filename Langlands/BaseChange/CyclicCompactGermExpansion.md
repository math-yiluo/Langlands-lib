# The determinant-weighted compact germ expansion on Iwahori tests

Let \(E/F\) be a cyclic extension of \(p\)-adic fields of degree \(r\),
with the module topology on \(E\). Let \(\kappa\) be a continuous
character of \(F^\times\) whose kernel is both the norm subgroup and
the elements of normalized order divisible by \(r\). Fix an order-one
uniformizer and the residue cardinality of \(F\). Use additive Haar
measure of volume one on \(\mathcal O_F\) and group Haar measure of
volume one on the standard maximal compact subgroup.

In ambient rank \(brs>0\), the theorem chooses admissible centered
cyclic Steinberg products indexed by the partitions of \(s\) with
their determinant intertwiners. For a block shape of size \(s\),
scale its block sizes by \(r\) and repeat it \(b\) times. The rotation
test of exponent \(krs\) for this shape evaluates a linear combination
of these traces as `howeGermShapePairing` times \((-1)^{(brs-s)k}\)
when \(k\) is coprime to \(b\). For any
reduced slope \(a/b\) and scalar \(c\) of order \(-a\), take a regular
semisimple element at which the rescaled power \(c\gamma^b\) has all
roots of multiplicative valuation one. For each compatible quotient
measure, its \(\kappa\)-orbital integral on bi-Iwahori-invariant
Schwartz–Bruhat functions is a unique linear combination of the
partition traces restricted to that slope. The same intertwiners
serve for all numerators \(a\).

The orbital integral is linear because the weighted orbit pullbacks
of Schwartz–Bruhat functions are integrable at regular semisimple
elements. Conjugacy invariance of the slope permits inserting its
cutoff into the orbital integral. When the partition traces vanish,
`cyclicCompactTraceVanishing` gives vanishing of the compact tempered
traces, and `kappaTwistedTemperedOrbitalDensity` gives vanishing of the
orbital integral. The resulting kernel containment puts the orbital
functional in the range of the dual of the trace map. Evaluating a
preimage on the coordinate vectors gives the coefficients. To prove
uniqueness, evaluate two expansions
on the repeated rotation-coset tests. These tests are
bi-Iwahori-invariant and fixed by the slope cutoff. The signed trace
pairing is injective on the partition coefficients.

This is the compact expansion of Waldspurger §III.4 in terms of the
unnormalized determinant-weighted orbital integral. The trace
normalization uses the rotation tests of §IV.1 and §V.11.
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
