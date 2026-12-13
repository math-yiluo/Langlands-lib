# A regular shifted mode on a compact Cartan

`exists_regular_shifted_fourier` specializes
`ShiftedTorusFourier.exists_regular_coefficient` to the exponential of a
compact Cartan. It takes the shift $\rho_\Delta$ and the coroot vectors
for a list with membership set $\Delta$. The input is a continuous
function $\varphi$ on the torus and a smooth lift
$F(X)=\exp(-\rho_\Delta(X))\varphi(\exp X)$ with nonzero mixed
derivative at zero.

Surjectivity of the exponential and commutation in the Cartan show that
the compact Cartan subgroup is abelian. To separate its points by
characters, the proof restricts the faithful real matrix representation
and extends its entries to the complex numbers. Its operators are unitary
because the subgroup lies in the maximal compact. The separation lemma
from `RhoCoverCompactCharacters` applies to this representation.

Write $m$ for the exponent of the character in the detected coefficient
and set $\lambda=m+\rho_\Delta$. This makes $\lambda-\rho_\Delta$
analytically integral. By `re_eq_zero_of_isAnalyticallyIntegral_sub_rho`,
$\lambda$ is purely imaginary on the compact Cartan. Its nonzero values
on the positive coroot vectors therefore give nonzero root pairings.
Negating roots handles the remaining pairings. The resulting regular
parameter and character still give a nonzero integral of $\varphi\chi$.

The shift and the use of all positive roots come from the identity limit
and elliptic pairing in Wallach, *Real Reductive Groups I* (1988),
§7.6.1, pp. 254–255, §7.7.2, p. 260 and §8.7.3, p. 325.
