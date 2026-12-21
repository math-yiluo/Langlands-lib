# Enlarging a projected test without changing its adelic lift

The comparison of coefficients in Arthur, *A stable trace formula III*,
§9, pp. 131–132, relates a test at $V$ to an adelic test by multiplying by
the outside unit. This module derives the change of level for the projected
spaces used with the central-character formula of *A stable trace formula I*,
§3, (3.6), p. 40.

Let $A$ be a `CentralDatum` for an affine group scheme $G$ over a number
field $F$. For two levels $L,M$ of $A$, `Enlarges L M` requires
$V=L.V\subseteq W=M.V$. It also requires that projecting $L.K$ to
coordinates outside $W$ gives elements of $M.K$, and that every element
of $M.K$ belongs to $L.K$ under the natural inclusion. This relation is
transitive by the formula for successive coordinate projections.

`Enlarges.eventually_of_outsideLevel` proves a uniform result. Fix any
compact open subgroup $U$ of the finite adelic group. For all sufficiently
large $W$, **every** pair of levels as above with $V\subseteq W$ and with
outside subgroups `outsideLevel U V` and `outsideLevel U W` satisfies the
subgroup conditions. The embedding follows from the definition by inverse
image. For the projection, apply `eventually_awayPart_mem` of
`LevelCoverage` to the compact image of $U$ in the adeles, with the inverse
image of $U$ as neighbourhood. Once $W$ contains the archimedean places,
removing the $W$ coordinates depends only on the finite part.

Assume $G$ locally of finite type and the height domain closed. For
$h:\texttt{Enlarges}\ L\ M$, `h.enlarge` is an injective linear map
from `L.space` to `M.space`. It restricts the adelic extension at $L$
to the $W$ coordinates, inserting identity elements elsewhere.

* A nonzero adelic value at $x$ implies that the coordinates outside $V$
  are in $L.K$ times the outside centre. Projection preserves this
  condition for $W$, by the subgroup hypothesis and central splitting.
* The extension is right invariant under $M.K$ by its embedding into
  $L.K$ and bi-invariance of the outside unit at $V$.
* On writing the part outside $W$ as $kz$ with $k\in M.K$ and $z$ central,
  the two transformation laws recover the original function from its
  restriction by multiplication by $\zeta(z)^{-1}$. Off this product both
  sides vanish. This proves `extend_slice`.

The restriction is a continuous central test by `levelSlice_mem_continuous`
applied to the original chosen lift. Its extension equals the original
adelic function, hence it belongs to the projected space. `adelic_enlarge`
records this equality. Since the level lifts use a common section,
`lift_enlarge` gives equality even of the chosen norm-one tests. Injectivity
and `enlarge_trans` follow from injectivity of adelic extension. This does
not establish compatibility of weighted character transforms under enlargement.
