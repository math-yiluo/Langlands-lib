# Normalized orbital matching through a power shift

`KPOrbitalMatchAt` compares two fixed Schwartz–Bruhat tests $g$ on $A$ and $f$
on $B$ at elements $y$ and $x$, respectively. It uses group measures on the two
unit groups and an identification $E$ from the stabilizer of $x$ to that of $y$.
Given a two-sided Haar measure on the latter and a compatible quotient measure
with convergent orbital integrals at $y$, it asks for a two-sided Haar measure
on the former pushed forward by $E$ to the given one, and a compatible quotient
measure with convergence at $x$, giving

$$
\Delta_B(x) O_x(f) = \Delta_A(y) O_y(g).
$$

Here $\Delta$ is `kpLieDelta`. This is the single-test version of
`KPOrbitalDescentAt`.

For a finite-dimensional semisimple algebra $B$ over a characteristic-zero
nonarchimedean local field, put $P(X)=(1+X)^n-1$ with $n>0$.
`kpPowerShiftMatch` takes $A=B$ and supplies one $f$ for each $g$ so that this
match holds at $(X,P(X))$ for every sufficiently small regular $X$, using the
identity on stabilizers and the same group measure on both sides.

The proof uses `powerShift_factor_local` on the support of $g$. Its compact
clopen set cuts the pullback $g\circ P$ down to a test without changing its
values on any conjugates of sufficiently small $X$. It also gives the reverse
inclusion of centralizers. The induced quotient homeomorphism transports the
orbital integrand and the compatible quotient measure. Regularity of this
measure supplies finiteness on compact sets for `regularOrbitalConvergence`.
Scaling the cutoff test by `kpPowerShiftScale` accounts for the change in
$\Delta$ by `kpPowerShiftDelta`.

`KPOrbitalDescent.powerShift` combines this with any `KPOrbitalDescent` along
$i:B\to A$. For each ambient Haar measure one Haar measure on the smaller unit
group works for all $g$. The matching points are $X$ and $i(P(X))$, with $X$
sufficiently small depending on $g$ and $i(P(X))$ regular. Descent gives
regularity of $P(X)$ in $B$. The Fitting formula for the divided difference
then implies regularity of $X$. Composing the two stabilizer identifications
and using the intermediate quotient measure in both equalities gives the match.
This applies in particular to the inclusion in `kpPowerOrbitalDescent`.
