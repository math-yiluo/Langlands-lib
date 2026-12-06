# Finite Euler polynomials of tempered cuspidal pairs from gamma orders

`finiteData_one_lPolynomial_specs` identifies the untwisted forward and dual
polynomials of an automorphic twist setup as Rankin–Selberg polynomials for
the actual local actions. A determinant twist by the trivial character
leaves the local representation class unchanged. Cuspidal local genericity
then identifies the class L-polynomial certificates with the symmetric
JPSS certificates in those actions.

`TemperedCuspidalPairEulerFromGammaOrderStatement` compares a cuspidal pair at
a finite place with a finite family at a chosen place above it. For
forward components tempered at those places, equality of the lower gamma
order with the sum of the upper ones implies equality of the lower forward
polynomial with the product of the upper forward polynomials after
substitution by the relative residue degree.

In `temperedCuspidalPairEulerFromGammaOrder`, compatibility of the cuspidal
contragredient with localization and tempered smooth duality give tempered
dual components. The analytic tempered L-polynomial theorem and uniqueness
give the open-disk root bounds for the certified forward and dual data. The
spectral gamma germs of these data give the order hypothesis for
`cyclicInductionPairEulerFromGammaOrder`. The residue cardinalities are the
absolute norms of the primes, so the substitution exponent is the upper
prime's inertia degree.

The comparison implements the extraction of the L-identity from the local
gamma comparison in Henniart–Herb, *Automorphic Induction for GL(n) (over
Local Nonarchimedean Fields)* (1995), §8.16, using the Library's tempered
L-polynomial theorem for the pole bound. Retained source ID
`henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
