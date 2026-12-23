# Density of the rational points of a torus at the archimedean places: proof

`Langlands.Global.torusInfiniteDensity` proves
[`TorusInfiniteDensityStatement`](TorusInfiniteDensity.md). For an affine torus $T$ over a number
field $F$, the group $T(F)$ is dense in $T(F_\infty)$.

The proof applies the reduction
[`torusInfiniteDensity_of_weilRestriction`](TorusInfiniteDensityReduction.md) to real approximation
for tori over $\mathbb Q$. The reduction needs the Weil restriction
$\operatorname{Res}_{F/\mathbb Q}T$ to be a torus over $\mathbb Q$, which is supplied by
[`AffineWeil.isTorus_restriction ℚ F T hT`](../GroupScheme/Torus/AffineWeilRestrictionTorus.md). The
extension $F/\mathbb Q$ is finite, and separable because $\mathbb Q$ has characteristic zero.

The route is the one described in the statement's Markdown. Milne, *Algebraic Groups* (2017),
Theorem 25.70, gives density of $G(\mathbb Q)$ in $G(\mathbb R)$ for connected $G$ over
$\mathbb Q$. It is applied to $G = \operatorname{Res}_{F/\mathbb Q}T$, using the Library's proof
of the case of tori over $\mathbb Q$.
