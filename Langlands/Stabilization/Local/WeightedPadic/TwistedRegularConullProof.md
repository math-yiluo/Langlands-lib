# Strong regularity almost everywhere in a twisted chart

`Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.regularConull`
proves `RegularConull`. For a `SourceSpace` over a nonarchimedean local field
$F$ of characteristic zero, almost every point of $G(F)$ for the given Haar
measure `M.D.dg` admits a `RegularModel` for the twist $\alpha$. This includes
twisted semisimplicity and a smooth affine model of the full twisted
centralizer, commutative with torus identity component. For the geometric
notion of strong regularity see Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §4.1, pp. 102–103. The proof below derives
conullness from a geometric open set and Haar nullity of its complement.

## Regular parameters over an algebraically closed field

Work first over an algebraically closed field of characteristic zero. Choose
a split pinning with maximal torus $i:T\hookrightarrow G$ and an origin $e$
such that $\operatorname{Int}(e)\circ\alpha$ preserves the pinning. Write $a$
for its action on $T$. To use the source part of `NormChart`, `exists_chart`
constructs an auxiliary target. The invariant lattice
$L=\ker(a^*-1)\subset X^*(T)$ is free of finite rank, so the diagonalizable
group with character group $L$ is a split torus. In `quotient_torus` the
character evaluation equivalence identifies the required lattice map with
the inclusion of $L$. Using the identity twist on this torus gives a chart
via `MW.LatticeNorm.chart`.

The finite geometric outer order hypothesis allows `NormChart.regular_torus`
to supply a nonempty Zariski open $W\subset T$ on which $i(t)e$ has a regular
model. Choose a point $t\in W$ and set $p=i(t)e$ and
$\sigma=\operatorname{Int}(p)\circ\alpha$. By `NormChart.fixed_le_sourceT`
the fixed subgroup functor of $\sigma$ lies in $i(T)$.

## From the torus to an open subset of the group

The map used in `tangent` is
$$
  f(g,z)=g^{-1}i(z)\sigma(g).
$$
Let $A=d\sigma$ and $D=1-A$. Twisted semisimplicity at $p$ and finite
geometric outer order give $\ker D^2=\ker D$ by
`TwistedSemisimple.ker_displacement`. Thus `RegularSlice.split` writes
every tangent vector at the identity as $-x+y+Ax$ with $Ay=y$.
On dual numbers $y$ belongs to the Lie algebra of the fixed subgroup, hence
lies in the image of $di$. Pairing $x$ with a lift of $y$ gives a tangent
vector at $(1,1)$ mapping to the prescribed vector.

`open_image` uses tangent surjectivity and smoothness of the source to
place $(1,1)$ in the smooth locus of $f$. Intersect this locus with the
open condition $zt\in W$. The image is nonempty and open because the
restriction is smooth. Over the algebraically closed field, `NormChart.lift_point`
gives lifts of its rational points satisfying the open condition. Translating
the image on the right by $p$ in `geometric_open` gives the desired open set,
since
$$
  f(g,z)p=g^{-1}i(zt)e\,\alpha(g).
$$
Every point so obtained is twisted conjugate to a point with a regular model.

## Rational points and Haar measure

`rational_open` applies this construction over $\overline F$. The given
inner power over $\overline F$ remains inner after further scalar extension
by `NormChart.geometric_order`. Project the geometric open to $G$ along the
open field extension projection. Above the image of an $F$-rational section
the fibre has only one underlying point. Thus every rational section meeting
the projected open $V$ lifts into the geometric open. The conjugacy just
proved allows `LeviDescent.regularOfConj` to descend a regular model.

The smooth connected affine group has integral Noetherian underlying scheme.
The lemmas in `Plancherel.RationalCellConull` express equivariance of point
evaluation under left translation and show, by local Zariski density, that
the preimage of every proper closed set has empty interior. With inner
regularity from `rationalPointHaarRegularity`, `noetherianClosedNull` therefore
gives measure zero for the preimage of $G\setminus V$. Every point without
a regular model belongs to this null set. Measure monotonicity finishes the
almost-everywhere assertion without a measurability assumption on the
exceptional locus.
