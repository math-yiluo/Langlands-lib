# Proof of the coefficients of the pinned even twist

`evenGLCoefficient` proves
[`EvenGLCoefficientStatement`](EvenGLCoefficient.md). For every number
field $F$ and every positive even $n$, the [pinned twist](EvenGLDatum.md)
of $GL_n$ has a realization with the
[scalar and sign coordinates](EvenGLCentres.md), and every such
realization satisfies [`SimpleValues`](SimpleTwist.md). The cases $n=2$
and $n=4$ are the specializations of the general case.

The proof applies `evenGLCoefficient_of` to three results.
[`evenGLDatum`](EvenGLDatumProof.md) supplies the realization, its geometry
and the two fixed centres. [`evenGLCentres`](EvenGLCentresProof.md) gives
the global character data. [`kerOneFacts`](KerOneProof.md) controls the
localization kernels. The numerical evaluation uses
[`simpleValues_of_neg`](SimpleValuesProof.md) with
[`fixedCoordinates`](FixedCoordinatesProof.md).

## A fixed positive even dimension

`pinnedGLValues_of` treats a fixed positive even $n$ and a number field
$F$. Existence takes a pinned realization $R$ from the datum statement
and global data $A$ for it from the centre statement.

Now let $R$ be pinned and $A$ satisfy `EvenGLCoordinates`. The datum
statement gives `SimpleGeometry R` and the fixed endoscopic centre
$\{1,d(-I_n)\}$, where $d(x)=\operatorname{diag}(x,\theta(x))$ is
`Doubling.graph`. The inputs of `simpleValues_of_neg` are checked as
follows.

- *Distinct signs.* `graph_neg_one_ne_one` shows $d(-I_n)\neq 1$ for
  $n>0$ using injectivity of $d$ and the $(0,0)$ entry of $-I_n$,
  which is $-1\neq 1$.
- *Cyclic action.* Both representations have kernel the whole Galois
  group, so each action quotient is a one-point group and hence cyclic.
  The private lemma `isCyclic_quotient_of_eq_top` proves this for any
  normal subgroup equal to $\top$.
- *Negation on the split line.* `theta_eq_neg` holds for any global data
  with a coordinate $e:\mathbb Z\simeq M_G$ such that the pullback sends
  $e(m)$ to $e(-m)$, and a coordinate $u$ of the split lattice with
  $u(\bar e(m))=m$, where $\bar e(m)$ is the image of $e(m)$. Every $x$ in
  the split lattice equals $\bar e(u(x))$ by injectivity of $u$. The
  descent equation `A.descends` and the pullback formula give
  $\theta(x)=\overline{e(-u(x))}=-x$ by linearity.

With these inputs and the coordinate $u$, `simpleValues_of_neg` gives
trivial localization kernels, $\tau_1(G)=1$, $\tau_1(H)=2$, $j=2$, $k=1$,
$c(\kappa_G)=2$, barred centre and outer group of order one, and
$\delta=1$. The coefficients are $1/2$, $1/2$ and $1$ in the respective
Mœglin–Waldspurger, Arthur and Kottwitz–Shelstad normalizations of
[Global](Global.md).

## All positive even dimensions

`evenGLCoefficient_of` applies `pinnedGLValues_of` to every positive even
$n$ and to $n=2=1+1$ and $n=4=2+2$.
