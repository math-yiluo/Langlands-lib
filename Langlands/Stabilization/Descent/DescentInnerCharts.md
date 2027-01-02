# Common measured charts on the inner image

`DescentInner.OnImage T V` asks for a diagram of VII.5.2 (1) at an
actual summand `y : K.Triple p` of an expansion on a quasi-split inner
host. It keeps `Site.Reads`, the two based derived covers and the
rational square of `T`. It can be used after changing coordinates on the
second cover. A witness is required only for the image predicate. No
representative is selected out of an empty fibre.

`DescentInner.charts` constructs `DescentEndpoint.CommonCharts` from
`DescentInnerChartsStatement` and `Measurements`. Its `uses` is the
intersection of that image with `DescentEndpoint.Identity`. For a good
identity triple on $G,G$, it uses the ordinary measured data indexed by
$G,V$. The other argument to the selection is a proof of existence in
that image. Thus different summands giving the same pin and places
use the same data. The construction leaves the summands themselves
separate. It makes no induction hypothesis at any cost.

## Ordinary inputs and the reduction

`Measured G V` takes one ordinary system with its identity coefficient,
one family of local pins, a chart with its germ conditions, and one family
of ambient Haar measures. `ExtendsPin` specifies just one distinguished
torus extension at each place, with its map on coroots. The other inputs
are as follows.

* On each local pin there is a triple with identity rational map.
  `Local.Data` gives measured orbital rows, coverage and convergence.
  For the same ambient measure on both sides, the normalized orbit
  integrals agree for rationally conjugate representatives of a row.
* A single `NilParameter` is constant along the rational orbits through
  each regular stable toral class, with one constant for the whole class.
* On extensions of product tests the ordinary evaluation `C.value dg`
  has a finite weighted expansion in products of linear forms on the
  first stable quotients. This is a one-group input. No matching
  identity between two global distributions is assumed.

`DescentInnerChartsStatement` asks for `Measured.Ready`. Using the same
torus extension twice gives specialization since both rational maps are
identities. The local Lie map is the identity, so the two enumerations
of rational orbits cover the same stable class without repetitions.
Reindexing and the individual orbital law give matching of each test
with itself. The parameter works on both enumerations. At a fixed place
the finite span of the corresponding factors of the expansion contains
all slices. `Measured.self` uses these conclusions to supply the exact
`SelfComparison`, using each test as its own witness for both directions
of local transfer. It retains the given chart and the prescribed measure
on both sides. Producing the ordinary inputs and filling out an entire
family of presentations are separate questions.

## Sources

The reduction makes explicit the ordinary data used in the tautological
case of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*
(2016). The finite expansion and orbital hypotheses are the formulation
here of the one-group analytic inputs.

* `moeglin-waldspurger-2016-twisted-stabilization-1`, III.6.1 (1), p. 376,
  and III.6.3, p. 383, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.5.6 (4)–(5) and the
  identity case, pp. 698–699, VI.5.8, pp. 703–704, VII.5.2 (1), p. 816,
  and VII.5.9 (1), pp. 830–831, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
