# Rational representatives in the pinned unipotent orbit

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Remark 2.3 and §§2.11, 16.6.2, uses a Kostant
section to specify a rational base point for regular parameters. This
module isolates the orbit needed for that choice. It makes no assertion
that the principal $\mathfrak{sl}_2$ slice is transverse whenever the Weyl
order is invertible.

Let $F$ be a nonarchimedean local field and $K=F^{\mathrm{sep}}$. Use
`RationalKostant.Compatible` to express descent of the pinning of the
Levi $M$ and the action through the unramified quotient on the full
character lattice in `LeviCoordinates`. The integral scalings $c_a$ of
the simple root maps are `RationalPinned.Invariant` if they are constant
on Galois orbits. The constant scaling $1$ has this property.

For a regular toral parameter $b$, choose a geometric vector $X$ above it.
`RationalPinned.Represents` requires a regular Cartan element $H$ with
coordinates those of $X$ and unit discriminant over $K$. The coefficient
chart uses the actual group and Lie base change equivalences. The image
of the rational vector $y$ in that chart belongs to
$\operatorname{Ad}(U^+)(H+f)$, with $f$ the lowering sum for the given
rank-one pairs. The predicate records the transformed Cartan coordinates
for every Galois element and a geometric group element carrying $y$ to
the Cartan vector, both before and after changing coefficients.

`RationalPinnedStatement` assumes compatible data, invertible Weyl order
and invariant scalings with invertible values over $K$. It asks for
existence of the rank-one pairs, independence of their lowering sum and
Galois invariance of this sum. For each such system and every $b$ it
asks for a single rational $y$ representing every $X$ above $b$, unique
up to $M(F)$-conjugacy. This is an internal descent statement. The
geometric transition in `PinnedCellStatement` and the cohomological
vanishing in `PinnedRadicalStatement` explain the orbit formulation.

Two comparisons are proved here. `RationalPinned.of_kostant` uses
`KostantPinningStatement` and `KostantBigCellStatement` under
`GoodCharacteristic` for the principal scaling. It retains the chart
and transporter and applies `IsKostantValue.inPinnedCell`.
`RationalPinned.move` assumes `PinnedCellStatement`, invertible Weyl
order and invertible scalings. For two witnesses over the same toral
orbit with equal lowerings, `LeviCoordinates.orbit_iff` supplies a Weyl
transition. The coefficient charts have identical Lie maps, so
`PinnedCellStatement.translate` places both points in one cell and
`KostantChart.rational_move` gives rational conjugacy.
