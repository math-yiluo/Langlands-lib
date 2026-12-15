# Comparing geometric coefficients with rational Witt vectors

For a field $k$ of characteristic $p$, write $W=W(k)$, $F=\operatorname{Frac}W$
when defined. `WittClosure` records an embedding of the geometric $p$-adic
coefficient field into an algebraic closure of $F$ over the canonical map
from $\mathbb Q_p$, together with a map to $k$ on the integral closure of $W$
extending the zeroth Witt coefficient. This allows geometric determinants
and integral tangent actions to be compared using the same embedding.

* `exists_extension` constructs these choices for algebraically closed $k$
  with a prescribed match on a common extension of $\mathbb Q_p$. Algebraicity
  extends the coefficient embedding. For the reduction, take a maximal ideal
  over the kernel of the zeroth coefficient and embed the resulting algebraic
  residue extension into $k$.
* `integral` uses the spectral norm criterion over the base integers and
  transports integrality along the map to $W$, as in
  `VirtualWitt.PeriodicEmbedding.integral`. `reduction` composes this
  integral restriction with the chosen map to $k$. It agrees with the zeroth
  coefficient for elements matching Witt vectors. Each element in the
  geometric maximal ideal has a power divisible by $p$, so reduction induces
  `residueEmbedding` on the geometric residue field.
* For perfect $k$, `integral_of_eq` and `unit_of_eq` use integral closedness
  to descend integrality of matching elements of $F$ and their inverses.
  In `order_of_eq`, if the geometric value equals that of $p^m$, dividing
  by $p^m$ gives a Witt unit. Thus the matching element of $F$ is nonzero
  of Witt order $m$.
