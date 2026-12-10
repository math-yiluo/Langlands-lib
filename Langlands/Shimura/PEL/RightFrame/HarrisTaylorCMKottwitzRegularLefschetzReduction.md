# Reduction of the regular-support Lefschetz–automorphic trace identity

`cmHarrisKottwitzRegularSupportLefschetzTraceReduction` proves
`CMHarrisKottwitzRegularSupportLefschetzTraceReductionStatement` at
universes `wS` and `wR`. For the given datum, coefficient, and level,
it derives `CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement`
from `CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement`
and `KottwitzReal.RegularCentreProjectionStatement` for every complex
coefficient structure. [Regular-support statement](HarrisTaylorCMKottwitzRegularLefschetz.md)
[Regular central projection](../HarrisKottwitzRegularRealTests.md)

The proof takes the exceptional set of primes from the geometric side.
At each allowed prime and coefficient place, the embedding \(\iota\)
determines the \(K\)-algebra structure on \(\mathbb C\).
`KottwitzReal.averageTestFunction` realizes the pointwise family
average as a test function. Central projection supplies a test \(f'\)
covariant under the full real centre, preserving the regular stable
orbital values and the traces \(\operatorname{ep}(P\otimes\xi)/N\)
in the inverse central character.

The geometric side accepts every nonempty family, so the proof applies
it to the family indexed by `Fin 1` with sole member \(f'\). Its average
is \(f'\) itself. The resulting product Haar measure \(\mu_H\) and
geometric side \(\Gamma\) give the identity
\(\iota(L)=|\ker^1(\mathbb Q,G)|\,\Gamma.\mathrm{value}\).
The one-copy automorphic cohomology trace theorem uses the same
real test, finite Hecke test, and \(\mu_H\). It identifies the alternating
trace with \(N\,\Gamma.\mathrm{value}\).
Commuting the two scalar factors yields the target equality for the
given \(N>0\). [One-copy automorphic cohomology trace](HarrisTaylorCMKottwitzCohomologyTraceProof.md)

This is the comparison of (5.2) and (5.3) in R. E. Kottwitz,
*On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, Invent. Math. **108** (1992), p. 663.
Lemma 3.2 and (4.1) on pp. 659–660 give the automorphic weights and the
common geometric value. [Published volume](https://www.cmat.edu.uy/~lessa/rotation/bibliography/Inventiones_Mathematicae-Vol_108.pdf#page=639)
