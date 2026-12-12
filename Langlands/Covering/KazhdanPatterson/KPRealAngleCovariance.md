# Covariance in the real angle chart

For a real place and an adjacent root \((i,j)\), write the root power
Hecke character in real place coordinates as
\(\operatorname{sgn}(x)^\varepsilon |x|^z\).
`kpRealRootExponent_re` identifies \(\operatorname{Re} z\) with
\(n(\lambda_i-\lambda_j)\) by comparing the norm of the character on the
idele supported at the place with coordinate \(\exp(1)\).

`kpRealAngleCovariance` gives two transformation laws for sections induced
from the height twist of the inducing character \(\omega\). Its hypotheses
require a primitive \(n\)-th root of unity in the number field, a covering
coefficient group killed by \(n\), and adjacent \(i,j\) whose root power
Hecke character for \(\omega\) is \(\chi\). At the positive lifted
coroot \(a(t)\), the root power identity at \(\exp(t/n)\) supplies the
scalar \(\exp(zt/n)\). The height twist supplies
\(\exp((\nu_i-\nu_j)t)\) and the Borel half modulus supplies \(\exp(t)\).
The height twist on the root power element is computed using the
unramified twist formula on a power coroot with the same diagonal
projection.

`kpRealCorootCovariance` gives the laws for any distinct pair \(i,j\).
In the positive coroot formula the Borel half modulus is
\(\exp((\rho_i-\rho_j)t)\), from the diagonal root power formula.
For odd parity, any lift of the coroot at \(-1\) acts by negation.
The adjacent case uses \(\rho_i-\rho_j=1\) and identifies the projection
of the half-turn with this negative unit coroot.

The projected half-turn in the rotation interval is the simple coroot
at the idele with real coordinate \(-1\) and unit coordinates at the
other places. In degree one this lifted half-turn is the corresponding
root power element, so it acts by the parity sign. In degree two the
root power character has even parity.
`kpRealRootParity_eq_zero_of_degree_two` derives this even parity from
`kpRealRootPowerParity` by evaluating the real character at \(-1\).
The existence of a primitive \(n\)-th root of unity in a number field
with a real place gives precisely the two degree cases needed for the
odd endpoint cancellation.

The root power character and the real rank-one calculation arise from
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§I.6 and §II.1.

`kpRealLinearCorootCovariance` gives the negative unit coroot scalar for
both real Tate parities in degree one, using the root power lift and the
unit norm of the sign idele.
