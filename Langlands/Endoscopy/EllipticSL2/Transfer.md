# Regular transfer equations for the elliptic torus

This is an application of the [orbital difference](Orbital.md) and the
[auxiliary comparison](Auxiliary.md) to the passage between functions in
Kaletha, *Covers of reductive groups and functoriality*, §4.7, pp. 69–70,
using Proposition 4.5.1 and Remark 4.5.2 as the comparison pattern. The
explicit factors are in the coordinates of Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, pp. 58–59 and Example 3.37, pp. 74–75.
The group on the covering side is the explicit [root cover](RootCover.md).

Let $T=E^1$ for $E=F(\eta)$, $\eta^2=d$ nonsquare. A `RegularMeasures`
family $m$ supplies the two left quotient measures at each $w=a+b\eta\in T$
with $b\ne0$. Fix a test function $f$ on $\mathrm{SL}_2(F)$, a pinning
parameter $t\in F^\times$, an absolute value $v$, and a complex scalar
$L$. Write $S_w(A)$ for `orbitSum` using $m(w)$ and weight $A$.
For a nonnorm choice of the second representative and under `LocalClasses`,
`transfers_iff_difference` identifies `Transfers` with the regular equations
$$
 g(w)=\kappa(t)S_w(\Delta(w,-))
 =\kappa(t) L\kappa(b)\sqrt{v(4db^2)}\,(O_0(f)-O_1(f)),
$$
where $\Delta$ is `factor` and $\kappa$ the norm sign. In particular $t=1$
uses the Example 3.37 normalization.

`TransfersRoot` imposes an equation for every lift $p$ of $w$. Its right
side `rootOrbitSum` uses `whittakerRoot` times the discriminant factor
`rootFactor` inside the sum. In characteristic zero under `LocalClasses`
and $L^2=\kappa(-1)$, `rootOrbitSum_eq` gives exactly
$\kappa(t)S_w(\Delta(w,-))e(p)$ for $e=$ `liftSign`. Hence
`transfersRoot_iff` identifies the ordinary equations with the equations
for the genuine function $p\mapsto g(\pi(p))e(p)$. The reverse implication
uses the section on which $e=1$.

`TransfersAuxiliary` imposes an equation on the induced torus for every
$y$ with $y/\bar y=w$. Its right side `auxiliaryOrbitSum` uses the
classical Whittaker factor twisted by $\rho(y)$ and multiplied by
`rootFactor`. Take χ-data satisfying `IsChi` and a character $\theta$ with
$\texttt{rootParameter}(\chi,x)\theta(x/\bar x)=1$ for all $x$.
For any choice $2\eta s$ of a-datum, `auxiliaryOrbitSum_eq` multiplies
`rootOrbitSum` by $\mu(y,p)=e(p)\rho(y)$. Both sum identities follow
from the factor comparisons by distributing the constant over the sum.
Since `auxiliaryComparison` uses the same multiplier, the transfer
equations correspond in both directions (`transfersAuxiliary_iff`).
Use the root section to lift $y$, and Hilbert 90 to find a $y$ over the
projection of any $p$ and cancel the nonzero multiplier. This last
comparison works for any $L$.

These predicates are pointwise equations at regular elements. They make
no assertion about existence, smoothness, convergence, or compatibility
of the measures, nor about identification of the root cover with a cover
constructed from endoscopic data.
