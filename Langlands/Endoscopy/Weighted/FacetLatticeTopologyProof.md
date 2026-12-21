# Compact openness of facet lattices and leading coefficient fibres

`Langlands.Endoscopy.Weighted.Facet.latticeTopology` proves
`LatticeTopologyStatement` from `FacetLatticeTopology`. For any chart with
tame coordinates, any rational position $v$ and any rational depth $d$,
the weak lattice $U$, the strict lattice $V$ and each fibre of `leading`
are compact open subsets of the rational Lie algebra $E$. This is the
topological input for pulling a function back by reduction and extending
it by zero, as described in `FacetLatticeTopology`.

## A finite set of coordinates

Let $K=F^{\mathrm{sep}}$. Choose an integral basis $(b_j)_{j\in J}$ of
the character lattice `D.X` by `Module.finBasis`. The map
`Chart.projection` extends a vector in $E$ to $K$, applies the inverse of
`Chart.expand`, then records the toral evaluations on the $b_j$ and all
root entries. This defines an $F$-linear map
$$
T:E\longrightarrow K^{J\sqcup R}.
$$
Indeed, extension of Lie vectors is semilinear for the inclusion $F\to K$,
and the subsequent maps are $K$-linear. Extension is injective by
`Lie.lieKernelMapLinear_base_injective`. Evaluation on a basis determines
an integral linear map, so `readBasis` and hence $T$ are injective.
`Chart.Coordinates.spec` identifies $T$ with the indicated entries of the
given tame coordinates included into $K$.

## From valuations to compact open subgroups

Use `LocalGalois.localNormedField` on $F$ and its spectral extension on
$K$. With $c=\texttt{LocalField.localLogScale}\ F>0$, `TameGrading.val_eq`
identifies the valuation of a nonzero tame coefficient $z$ in real
coordinates with $-\log\|z\|/c$. Thus `norm_cuts` gives
$$
\operatorname{val}(z)\ge t \iff \|z\|\le e^{-tc},\qquad
\operatorname{val}(z)>t \iff \|z\|< e^{-tc}.
$$
Both equivalences hold at zero since its valuation is infinite and the
radius is positive. Here $t=d$ on the basis and $t=d-v(\alpha_a)$ on root
$a$. These formulas apply at every rational cut.

For a toral component $H$, the characters $\chi$ satisfying
$\operatorname{val}(H(\chi))>d$ form an additive subgroup by the valuation
inequality. If it contains the basis, its associated $\mathbb Z$-submodule
contains the whole span (`strict_on_basis`). Thus $V$ is precisely the
finite intersection of the strict norm conditions on $T$. The module
topology makes $T$ continuous, so $V$ is open. Since $V\subseteq U$, the
subgroup $U$ contains a neighbourhood of zero and is open as well. Both
open subgroups are closed.

For compactness, `compactOpen_of_coordinates` uses only the forward
implication from membership in $U$ to weak coordinate bounds. A common
nonnegative upper bound for the finitely many radii bounds the sup norm
on $T(U)$. Smoothness gives finite dimensionality of $E$ by
`Lie.finite_lieKernel_of_smooth`. Hence the range of $T$ is a
finite-dimensional normed space over the locally compact field $F$.
By `FiniteDimensional.proper`, the closed ball in **this range** is compact.
The inverse of the linear equivalence onto the range is continuous by
finite dimensionality. Its image of the ball contains $U$, which is
therefore compact by closedness. The closed subset $V$ is compact too.
This argument needs no local compactness of $K$.

## Fibres in the ambient Lie algebra

`compactOpen_fibre` first handles the empty fibre. Otherwise choose $x\in U$
with leading coefficient $z$. For $y\in U$, additivity and
`Chart.Coordinates.leading_zero_iff` give
$\operatorname{leading}(y)=z$ exactly when $y-x\in V$. Conversely, every
$w+x$ with $w\in V$ belongs to $U$ and has leading coefficient $z$. The
fibre is the image of $V$ under the homeomorphism of $E$ given by adding
$x$ on the right. This proves both assertions without any assumption on
the image of reduction.
