# Compact integrations in the local weighted deformation

Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 248–249 and §6, pp. 250–254, rewrites the deformation sum using
polynomial logarithms in inner coordinates and an integral over a fixed
compact set of outer representatives. See especially (6.3)–(6.5).
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(3), pp. 187–189 and II.1.5, pp. 194–196, require a power
estimate for the modified weights. `LocalDeformationStatement` states
a local field criterion for the expansion used in II.4.7, pp. 307–308.

## The compact variables

`splitParameters` lists the split coordinates and their inverses. Thus a
polynomial in these parameters restricts to a Laurent polynomial on the
torus. `compactTerms` consists of iterated integrals. The outer variable
$y$ ranges over a compact space with finite measure. The inner variable
$x$ is integrated over the compact set $K$ of a `LogChart` with its Haar
measure. The integrand is the chart's product of logarithms multiplied by
its fixed bounded test and by $u(a,y,x)$. The latter must be locally
constant at every $(1,y,x)$ with $x\in K$. This condition concerns only
the factor left after extracting the fixed density and the logarithms.

`CompactTermsStatement` reduces finite combinations of these integrals
near one to finite combinations of single chart values of the same degree.
Indeed, compactness of $Y\times K$ allows $a$ in the extra factor to be
replaced by one uniformly near one. Compactness of $K$ makes the map
$y\mapsto u(1,y,\cdot)|_K$ locally constant. Its finitely many values
can be incorporated into new tests by extending by zero off $K$. Each
fiber contributes its measure as a scalar. Reindexing the parameter
coordinates is bounded by one in the sup norm.

## Radius and constant terms

`SplitRadiusStatement` uses `LocalGalois.localNormedField` with the original
topology. If $d$ is the sup norm distance of the split parameters from
their value at one, it asserts `IsRadius d` and $d^t\le$ `coordinateRadius`
near one for some $t>0$ independent of the coordinate set. The comparison
`Langlands.HarmonicAnalysis.haarAbsoluteValueComparison` expresses the
residue-normalized absolute value as the $t$-th power of the chosen norm.
Inversion preserves the distance to one on units of norm one. A bound by
$C d^e$ therefore gives a bound with exponent $e/t$ for `coordinateRadius`.

`PairedSeparationStatement` asserts separation of constants for both tori
from the small root bound on the source, the residue characteristic bound
and `TwistRoots`. For the target, a constant agreeing with a positive part
has constant term zero in the sense of `HasConstantTerm`. Pulling back
this assertion by the torus map reduces it to source separation.

`WeightedDescent.CompactReduction` asks for the compact integral formula
in general position on each generator and at each ambient Levi, and for
the limit defining the unshifted value. `LocalRealizationStatement` also
requires separation, the choice of the top form, `ParabolicRows` and
stability of the geometric span on generators. It concludes `Realizes`
with the residue-normalized radius and the expansion with unshifted value
for every element of the span. The intended deductions use the chart
criterion followed by the ordinary shift recursion.

These are derived statements. The geometric change of variables producing
the compact formula, the behavior of its remaining factors at one and the
general parabolic identity remain hypotheses for an application.
