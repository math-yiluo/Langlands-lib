# Centralizer reduction of an endoscopic coefficient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.1 pp. 393–399, reduce the coefficient identity in II.3.8 p. 294 to
comparisons on centralizers. `CentralizerReductionStatement` isolates the
tensor calculation for a fixed class $J$ and a stable geometric distribution
$\delta$. The quasi-split inner identity convention has its own formula
`rhoIdentityJ` in `EndoscopicCoefficient`.

## Inputs and normalizations

`Slots` indexes the summands in (3) by an elliptic parameter and a primed
class over $J$. The injection on lattices makes this latter class unique when
it exists. `stableTerm` takes the corresponding stable coefficient before
transfer. `transferTerm` applies the pullback on the logarithmic factor and
the map on the induction quotient. All factors are in fixed Haar coordinates
and use a common denominator for scaled roots. `OrbitalWeights.rho` uses
`rationalRhoJ` with signed weights on a basis in this same source fibre.

`CentralizerReduction` records the following local inputs for the calculation.

* The projection to $\bar S_J$ has the fibres of the center diagram on p. 398.
  The upper weight is the matrix factor of II.1.12, identified with the
  reciprocal kernel order. The lower weight uses the barred datum.
* Write $j$ for a representative in $\dot Y_M$ and $a_j=c_M[j]$. Write
  $\Delta_j$ for the factor in (8) and $\Delta'_{s,j}$ for its auxiliary
  counterpart. The relatives at the base point satisfy
  $d_s\Delta'_{s,0}=\Delta_0$. The two factors transform by the same ratio
  under stable conjugacy, expressed without division by cross multiplication.
* For a slot $s$, $\tau_s$ is the coefficient in simply connected centralizer
  coordinates. In (5) the primed stable coefficient is
  $e_s d_s\,\mathrm{desc}^{st}_s(\tau_s)$, with the cover maps included in
  the descent. The transfer in (6) of the descended term is
  $\sum_j a_j(\Delta'_{s,j}/\Delta_j)P_j(C_s\tau_s)$.
  Here $C_s$ denotes nonstandard transfer followed by the cover map, and
  $P_j$ includes transfer to the centralizer, the cover map and descent.
* In the distribution variable the transfer of $\delta$ decomposes as
  $\sum_j a_j\tau[j]$ as at the end of p. 399. This is the unweighted
  transfer input, distinct from comparison of logarithmic coefficients.

## Consequences

For empty $\bar S_J$ the endoscopic sum vanishes as in (12). The two auxiliary
normalizations cancel by (9). `Nonstandard` expresses (2) in common barred
coordinates after the cover maps, namely $C_s\tau_s=c_s^{-1}\sigma_{\bar s}$.
Given these comparisons, (10)–(14) give

$$\rho_J^{\tilde G,\mathcal E}(\mathbf M',\delta)=
\sum_j a_j P_j\left(\sum_{\bar s}\bar i_{\bar s}\sigma_{\bar s}\right).$$

`Ordinary` expresses the subsequent use of III.1.4(ii), III.3.2(2) and
III.4.1 on p. 399. Each pushed barred sum is the ordinary coefficient at
$\tau[j]$, including ordinary vanishing for empty $\bar S_J$. Under this
additional hypothesis the result is (15), the ordinary coefficient of the
transfer. Constructing the centralizer data, proving the descent and
comparison inputs for triplets, and deriving the empty-set criterion from
the split components are outside this calculation.
