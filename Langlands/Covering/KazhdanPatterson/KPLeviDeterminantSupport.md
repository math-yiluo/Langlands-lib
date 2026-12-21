# Integral scalar tests and block determinants

Write $g=(g_i)$ in a linear Levi of rank $r>1$, with block sizes $r_i$,
block determinants $d_i$ and total determinant $d$. `KPBlockUnitSupport`
requires the pairing of every integral unit $u$ with
$d^{r_i(2c+1)}/d_i$ to be trivial for every block. These quantities come
from `blockLeviCocycle_centralCommutatorCharacter`.

Under Mezo's Assumption One and the exponent bound on the pairing values,
`KPBlockUnitSupport.det` shows that every $H(u,d_i)$ is trivial. Indeed,
putting $a=H(u,d)$ gives $H(u,d_i)=(a^{2c+1})^{r_i}$. Multiplying over the
blocks shows that $a^{r(2c+1)-1}=1$. The exponent is coprime to $n$, so
Bézout's identity gives $a=1$.

For the Hilbert symbol or its inverse at a tame place, `det_power_unit`
uses `hilbertPairing_unit_iff` to write $d_i=b_i^n a_i$ with $a_i$ an
integral unit. The proof chooses $b_i$ as a power of a local uniformizer.
Finally `correct` uses `exists_kpLevelScalar` for a normalized integral
splitting to lift a tuple of compact block scalars. In block $i$ the scalar
is $a_i^{B_i}$ where $n A_i+r_i B_i=1$, using coprimality in rank $r_i$
(and the identity for rank one). Right multiplication by the inverse
of this lift leaves determinant $(b_i a_i^{A_i})^n$ in each block, so the
result belongs to `coveredLeviPowerSubgroup`.
