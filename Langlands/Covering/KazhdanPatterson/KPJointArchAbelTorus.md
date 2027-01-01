# A single archimedean weight on the diagonal torus

For $z$ in `ordinaryDiagonal` with diagonal idèles $z_0,z_1$, put
$\Delta(z)=1-z_1z_0^{-1}$ as an adele. This is `torusShearDifference`.
It vanishes on scalar rational pairs and restricts to
`abelPlaceDifference` at every place on regular rational pairs, by the
formula for `splitShearScale`. It is continuous by `continuous_diagonalIdeles`.

For an infinite place $w$, denote the additive projection by $P$ and let
$g(k)$ be the local matrix of `translatedBase` at a compact conjugator $k$.
The weight `archTorusWeight` is the complex value of

$$ J(z)(x,k) = \texttt{archAbelWeight}(P\Delta(z), Px, g(k)). $$

Multiplying $z$ by a torus element whose two components agree at $w$ and
adding a shear offset that projects to zero at $w$ leave the weight unchanged.
Indeed the local ratio of diagonal entries is unchanged. The integral
against a continuous compactly supported test is absolutely convergent.
For a jointly continuous compactly supported family of tests indexed by the
torus and a continuous torus argument for $J$, the integral varies
continuously by `continuous_archAbelWeight_integral`.

`integral_archTorusWeight_regular` identifies the integral at a regular
rational pair with `placeAbelIntegral` at $w$. Their weights agree away
from the null set $Px=0$ by `placeAbelWeight_eq_regular` and
`archAbelWeight_regular`.

For a scalar rational pair and a continuous compactly supported test $f$
with `JordanArchCancellation`, `integral_archTorusWeight_scalar` proves

$$ \sigma(B)\int J(z)(x,k) f(x,k)\,d(\rho\times\kappa)(x,k)
   = -\texttt{jordanPrimitiveMass}(f), $$

where $\sigma$ is the local additive Haar measure, $B$ its open unit ball,
$\rho$ additive Haar measure on the adeles and $\kappa$ the finite measure
on `jordanCompact`. The first term of `archAbelWeight_zero` depends only
on $k$ and disappears by Fubini and `integral_eq_zero_of_jordanArchCancellation`.
The negative logarithmic term gives the displayed equality by
`jordanPrimitiveMass_eq_log`.
