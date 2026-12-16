# Compact support and finite power fibres on Levi classes

`KPLeviClass.ambientSupport B Ω` consists of rational Levi classes whose
ambient characteristic polynomial, mapped to the adeles, occurs on the set
$\Omega$ of adelic matrices. This allows the matrix in $\Omega$ to differ
from the rational representative even in its Jordan block sizes.

For compact $\Omega$ this set is finite. The compact coefficient argument
from `GeneralLinearEllipticClassFinitenessProof` gives only finitely many
possible rational characteristic polynomials. Following the divisor argument
of `LeviClassSystem`, each block has characteristic polynomial among the monic
divisors of the ambient polynomial. For each such divisor the rational matrix
class finiteness theorem gives finitely many block classes. The product of
these finite sets bounds all possibilities, including nonsemisimple classes.
This proves `finite_ambientSupport` and the summability criterion
`summable_of_ambientSupport`.

There is also a version for a compact constraint imposed on the $n$th power,
for any $n>0$. Over any field, fix a block of size $s$ whose power has
characteristic polynomial $p$. By Cayley–Hamilton, $p(X^n)$ annihilates
the block. The lemma `BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero`
shows that the block characteristic polynomial divides $p(X^n)^s$. This is
nonzero by injectivity of polynomial expansion. The same finite divisor and
class argument proves `finite_power_fiber` over the entire rational class
space. Pulling back the finite ambient support by the power map gives
`summable_of_ambientPowerSupport`.
