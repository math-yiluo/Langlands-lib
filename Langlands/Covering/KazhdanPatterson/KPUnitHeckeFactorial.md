# The unit orbital identity for degree prime to the rank factorial

`kpUnitHeckeFactorial` proves the unit case of the Hecke integral identity over a
characteristic-zero nonarchimedean local field $F$ for $\gcd(n,r!)=1$, $|n|_F=1$,
with $F$ containing a primitive $n$th root of unity. This is a restricted range of
Kazhdan and Patterson, *Towards a generalized Shimura correspondence* (1986), §5,
Corollary 5.4. The factorial hypothesis is stronger than coprimality with the least
common multiple of the composite integers up to $r$.

The conclusion `KPUnitHeckeComparison` uses the Steinberg cocycle with the determinant
twist and either orientation of the Hilbert norm-residue pairing. For a normalized integral
splitting it compares the unit coset functions on the linear and covered groups. The
covered central character restricts to the given coefficient character on the kernel
and to the linear central character on scalar power lifts. The comparison holds at every
$\xi$ with regular semisimple $\xi^n$, with the twisted star lift, the Weyl factors and
all the quotient measures in `KPHeckeIntegralIdentity`. The proof uses neither faithfulness
of the coefficient character nor a separate hypothesis on the intersection of the center
with the image of the splitting.

In ranks zero and one all matrices are diagonal, so `kpHeckeIntegralIdentity_unit_of_diagonal_conj`
applies. In higher rank `kpUnitHeckeComparison_of_primeFactors` computes the torus pairing
from the Steinberg defect and determinant twist. It uses
`kpHeckeIntegralIdentity_unit_of_integralUnitFunctions` to reduce to the integral subgroup,
then `kpIntegralUnitIdentity_of_noncoprimeCentralizers` and
`kpIntegralNoncoprimeCentralizerIdentity_of_factorComparisons` to reduce to the factors of
a torsion centralizer. Here $|n|_F=1$ forces $n$ prime to the residue characteristic by the
valuation of multiples of that characteristic. `kpIntegralFactorAssembly` leaves the
prime-rank weighted comparisons and the even-degree sign identity in ranks two and three
as explicit inputs under the composite coprimality hypothesis.

Finally every positive integer up to $r$ divides $r!$. Thus the factorial hypothesis
implies composite coprimality and excludes any prime divisor of $n$ of size at most $r$.
In ranks at least two it also excludes even $n$, so both inputs are vacuous.
