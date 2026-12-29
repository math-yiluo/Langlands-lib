# Geometric Lie bounds for charts anisotropic modulo the center

`Langlands.Endoscopy.Weighted.Facet.AnisotropicChartBoundsStatement` concerns
one chart `C` of a connected reductive group over a nonarchimedean local
field `F`, with a finite residue field `k` identified by a `FieldFrame`, a
tame frame and its grading. Assume `WaldspurgerGood N (ringChar k)` and
$\operatorname{rank}_{\mathbb Z} X \le N$ for the full character lattice of
the based datum. The chart is normalized by words `W` and realizes a
transport `t`. Its torus contains a maximal split torus over `F`
(`Chart.MaxApartment`). The equality `t.minimalRoots = R` means that every
root of the chart vanishes on every rational direction invariant under the
character action of `t`.

For any rational toral point $v$ satisfying `t.Position v`, any $g\in G(F)$,
any $d\in\mathbb Q$ and any $X\in\mathfrak g(F^{\rm sep})$, the assertion is
\[
  \operatorname{Ad}(g)X\in L_{v,d}\quad\Longleftrightarrow\quad X\in L_{v,d}.
\]
Here $L_{v,d}$ is `Chart.splitBound` from `FacetBase`. The toral component
must have valuation at least $d$ on every character and the coefficient of
root $a$ must have valuation at least $d-v(a)$. The action is
`Chart.geometricAdjoint` from `FacetModelPieces`. No special base is chosen.

## Mathematical origin

This is the bounds clause of `Chart.Carries` from `FacetMotion` in the case
of a central translation. Indeed, if $w=v+l$ with `t.RationalDirection l`,
then `Transport.minimalRoots` from `FacetIwahoriHecke` gives $w(a)=v(a)$
for every chart root under the displayed root hypothesis. Thus
$L_{w,d}=L_{v,d}$. This isolates the preservation expected when the split
directions are central and the reduced apartment is a point. The assertion
leaves the displacement on characters unspecified. By `Chart.fixes_iff`,
identifying $g$ as a member of the full fixer would additionally require
`valuationHeight C.G g = 0`.
