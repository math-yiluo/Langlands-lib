# Reducing the finite cover of the moving quotient to intermediate statements

`Langlands.Endoscopy.Weighted.Unramified.RaoCover.raoCover_of` derives
[`RaoCoverStatement`](RaoCover.md), the finite cover of the moving quotient
used in the local deformation of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–195, from thirteen
statements of the Library. The table identifies the hypotheses and the
parts of each statement that the proof uses.

| Hypothesis | Statement | Part used |
| --- | --- | --- |
| `walls` | [`GradedWallsStatement`](GradedWalls.md) | all |
| `chambers` | [`RaoChambersStatement`](RaoChambers.md) | `CoarseHeightsStatement` |
| `heights` | [`RaoHeightsStatement`](RaoHeights.md) | both parts |
| `inverse` | [`RaoInverseStatement`](RaoInverse.md) | all |
| `coord` | [`RaoRadicalStatement`](RaoRadical.md) | all |
| `levi` | [`RaoLeviStatement`](RaoLevi.md) | all |
| `domain` | [`RaoDomainStatement`](RaoDomain.md) | all |
| `realize` | [`RaoRealizationStatement`](RaoRealization.md) | all |
| `pres` | [`RaoPresentationStatement`](RaoPresentation.md) | all |
| `term` | [`RaoTerminalStatement`](RaoTerminal.md) | `RaoMatchingStatement` |
| `comp` | [`DensityComponentsStatement`](DensityComponents.md) | `DensityCoverStatement` |
| `chart` | [`DensityChartStatement`](DensityChart.md) | all |
| `gallery` | [`DensityGalleryStatement`](DensityGallery.md) | all |

The statements whose density data carry a compact parameter are used in
the universe `max u w` of the ambient group $G$ and the Levi group $M$.

We use the notation of `RaoCoverStatement` and `RaoGeometry`. The data
include the parabolic motion $Q$, the moving
orbit $P$, the orbit measure $ν$ for $A_0\le H$, the radical orbit $R$ with
shift $a$, the closed embedding $j:R.G(F)\to G$, the group scheme $G_0$
with cocharacter $χ$, the Lie vector $X_0$ with exponential $p_0$, the
coordinates $i:F^α\to W_{\ge 2}$, the morphism $k:G_0\to R.G$, the
identification $f:G_0(F)\cong M$, the points $o$ and $y_0=o\,f(p_0)$, the
compact subgroup $L\le M$ with Haar measure, the root set $Φ$, the Levi
space $\mathfrak a$, the reference chamber $P_0$ and the heights $H_0$.

## Coordinates and the measured orbit

1. `coord R` gives the exponential homeomorphism `Exp` from $F^{R.n}$ onto
   the radical of $R$ with `R.FilteredExp Exp`, and, for the index types
   $α,α$, the measurable equivalence `coord` from
   $(F^α\times F^α)\times U_R$ to $F^{(α\sqcup α)\sqcup R.n}$, continuous
   in both directions and equal to the concatenation with the logarithm.
   Since the range of $i$ is the space of weights at least two, it lies in
   the space of weights at least one.
2. `levi` gives the topological isomorphism $s:U_R\cong U$ with $s(n)=j(n)$,
   a Haar measure `du` on $U_R$ carried by $s$ to the measure of $Q$, the
   commutation of $Q.D.P.i(M)$ with the shifts, the exponentials
   $E_0(x)$ of $i(x)$ in $G_0(F)$ and their images $ζ(x)$ in the Levi of $R$,
   compatible and with closed product embedding $(x,n)\mapsto ζ(x)n$.
   With $ξ(x)=C.\mathrm{right}(o,f(E_0(x)))$, the last clause of `levi`
   applied to $X_0$ and $p_0$ gives $ξ(x)=C.\mathrm{conj}(f(q),y_0)$ whenever
   $q^{-1}\cdot X_0=i(x)$ for $q$ in the dynamic parabolic.
3. The Haar transport of `coord` applied to additive Haar measure on both
   vector blocks and to `du` gives an additive Haar measure `dz` preserved by
   `coord`.
4. `domain` gives that `raoDomain χ X₀ i` is open and admits an expanding
   scalar, and, for $ξ$, the orbit membership, a polynomial nonzero
   somewhere on the domain, the normalization of the density in dimension
   zero and `RaoLinearAction`.
5. The private definition `package` assembles these into `RaoData`. The
   two additive blocks have the same index type $α$ and carry additive Haar
   measure. The compact parameter is a point with zero measure and the
   test and coefficient are zero. In dimension zero the private lemma
   `haar_point` shows that additive Haar measure on $F^α$ has total mass
   one, because its normalizing positive compact set is the whole space.
   This gives the `point` field.

## Realization and presentation

6. `realize`, applied to $Q.D$, the data of step 5, $P$, $y_0$, the
   dynamic parabolic image and $L$, the radical isomorphism $s$ and the
   scalar $d_0$ of `RaoGeometry`, gives a Levi average $V$ and a `RaoModel`
   $Z$ with $Z.j=j$ and $V.s=s$. In particular $V.s$ is surjective. The
   data of $V$ and $Z$ replace the one-point parameter of step 5 by the
   product of $L$ and the compact group of $Q$ (`RaoData.withCompact`).
   The product carries the measure $(c\,dl)\otimes dk$ for some $c>0$.
7. `pres Z` gives a compact box $W$, a presentation $T$ of $P$ for the
   quotient measure of $Q$ and a reference $J$ for its marginal, with
   $T.j=Z.j$, $T.r=Q.D.P.i\circ V.r$, $T.k=V.k$ and $J.f$ the marginal of $V$.
   In `RaoModel.chart` the test at $(y,g)$ is
   $P.f(B.\mathrm{conj}(V.k(y),Z.i(g)))\,P.ω(V.k(y))$.
   The coefficient at $x$ is $P.ω(T.r(x))$.
8. `chart` applied to the density data of $W$ gives joint coordinates $q$.

## Weights and degrees

9. `RaoWeights` evaluated at the degree-zero chart of $q$ gives Levi data
   $L_0$ and extremal data $D_0$ with the listed roots outside $P_0$,
   algebraic orbit vectors, the norm formula on the original radical, the
   twisted weight of the modified heights near one, the graded walls, and
   for every coordinate a chamber on whose restricted roots its weight is
   nonnegative.
10. For each $g\in G$, `CoarseHeightsStatement` applied to $H_0(g)$, whose
    negative is a positive orthogonal set by the Iwasawa heights, gives
    projected heights $G_1(g,\mathfrak l)$ on each intermediate Levi space
    $\mathfrak l$.
11. `inverse` gives the vector $y$ in the wall algebra recovering $n$ from
    the radical substitution on positions, and a degree $d$ for which the
    finite family $g\mapsto ρ_ω(g)v_ω$ of $D_0$ evaluated at
    $\mathrm{Exp}(y)^{-1}$ has triangular output and is continuous. Let $L$
    be $L_0$ on the chart of degree $d$, with intermediate heights
    $G_1(j(n),\mathfrak l)$, let $D$ be $D_0$ over $L$, and let
    $p_ω(b,z)=ρ_ω(\mathrm{Exp}(y(b,z)))^{-1}v_ω$.
12. Substituting the concatenation formula of `coord` and the recovery
    identity, $p_ω$ evaluated at the radical substitution of $n$ is
    $ρ_ω(n)^{-1}v_ω$ for every position $b$.

## Heights on the presentation

13. `T.Heights D p` holds with the height family $n\mapsto H_0(j(n))$.
    Positivity is that of the Iwasawa heights, the intermediate heights are
    those of step 10, the norm formula is that of step 9, the vector
    identity on the box is step 12, and near one the weight on $j(n)$ is
    the twisted weight of the modified heights. The two
    invariances of the weight under $T.r$ on the left and $T.k$ on the right
    are `IwasawaWeightStatement`, the first part of `heights`.

## The gallery for each coordinate

14. Fix a coordinate $ω$ and a chamber $T'$ from step 9 on whose restricted
    roots its weight $λ_ω$ is nonnegative. The orders of $D$ are the
    pairings of $λ_ω$ with the sums of $c_i$ times the restricted roots
    for indices $i$ of a given label with $α_i\in T'$.
15. For every $u\in U$, $\exp(-λ_ω(H_0(u,T'))/s)$ is the norm of a field
    element. Indeed $u=j(n)$ for some $n$ in the radical of $R$, since $U$ is
    the image of that radical under $j$. By the norm formula this number is
    $\|ρ_ω(n)^{-1}v_ω\|$, and the supremum norm of a finite vector is
    attained at a coordinate, chosen by `Finset.exists_max_image`.
16. `walls` with the dominance of step 14 and the field norms of step 15
    gives `AdjacentHeights` for $λ_ω$ at $T'$. With the orders of step 14
    and the avoidance of one by the characters, `IwasawaGalleryStatement`,
    the second part of `heights`, gives a height gallery $Γ$ adapted to $Q$
    at its first chamber, its motions, labels and degrees, the common
    quotient measure and points, the sums of the degrees for each label and
    $Γ.v(\mathrm{last},g)^s=\exp(-λ_ω(H_0(g,T')))$.
17. Taking $s$-th roots, the terminal height of $Γ$ at $Z.j(n)$ is
    $\|ρ_ω(n)^{-1}v_ω\|$. By step 12, for every $b$ in general position
    sufficiently close to one and for almost every $x$ in the box with
    respect to `U₀.ν`, $\|p_ω\|$ at the radical substitution of $n$ equals
    that terminal height for all $n$ and all auxiliary coordinates $z$.
    `RaoMatchingStatement`, the second part of `term`,
    applied to the reference $J$, the surjectivity of $V.s$ and the
    agreement of the moving points, gives measurable comparison functions
    matching $\|p_ω\|$ on the reference and the terminal property of $Γ$.
    The norms $\|p_ω(b,\cdot)\|$ are measurable by the continuity from
    step 11. This is `J.Along Q D p`.

## The cover

18. `gallery`, applied to the density of the positions, the triangular
    outputs of step 11 and `J.Along Q D p`, gives `D.Denominators p` and
    `D.Bounds p`.
19. $T.j=j$ is continuous as a closed embedding and $T.k$ is the
    continuous map $V.k$ followed by the inclusion of the compact group.
    `DensityCoverStatement`, the second part of `comp`, applied to
    `Components` for $ν$, the presentation $T$, the heights of step 13 and
    the conclusions of step 18, gives `(P.restrict le).Cover S ν.ν`.

The module [`RaoCoverProof`](RaoCoverProof.md) applies the reduction to
the proofs of all thirteen statements.
