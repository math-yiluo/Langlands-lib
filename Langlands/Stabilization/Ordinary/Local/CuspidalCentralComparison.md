# Central comparison on a test with zero constant term

`CuspidalCentralComparisonStatement` adapts the central deformation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.7.4, pp. 401–405, especially (3)–(4) on p. 404. The
application is to the elliptic unipotent coefficients in Arthur,
*A stable trace formula III*, §3, p. 31. Work over a nonarchimedean
local field of characteristic zero, with the invariant and endoscopic
weighted integrals in `ComparisonInputs`.

Fix a single test $f$ on $G$. Assume that the two weighted integrals
agree on $f$ for every regular orbital row of $M$ that is regular in
$G$. Given `EquisingularExpansion` for these integrals, they agree on
$f$ for all distributions in `equisingularSupport`.

Suppose also that the normalized constant term of $f$ along $M$
vanishes and the local comparison induction hypotheses hold for the
specified domain of rows. Then agreement extends to the linear span
of `cuspidalComparisonGenerators`. Each generator is supported over
a set $O$ and has two `CentralChart.Develops` expansions in a common
chart, with common intermediate inputs. The ambient logarithmic
coefficients are arbitrary on both sides, including at nonmaximal
lattices. The restriction to $f$ kills every such coefficient.

The result requires the regular identity only on the given test. The
regular comparison, existence of expansions, and a spanning assertion
for a specified semisimple fibre remain separate geometric inputs.
