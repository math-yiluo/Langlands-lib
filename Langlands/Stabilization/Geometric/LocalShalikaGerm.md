# The germ representative at a class from the ordinary Shalika laws

Sources: C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, II.2.1, in the form of the statement `OrdinaryShalikaLaws`
of `Langlands.Stabilization.Local.Weighted.GermsStatement`. The germ
representative is used at every semisimple class in the construction of
J. Arthur, *A stable trace formula III*, §3, pp. 30–33
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

The construction of the local epsilon maps in
`Langlands.Stabilization.Geometric.LocalCentralEpsilon` and
`Langlands.Stabilization.Geometric.LocalCentralCancellation` takes, at every
class `c`, a germ representative `g c` with
`IsGerm A (classFilter p c) (g c)` as a hypothesis. This module obtains one
from `OrdinaryShalikaLaws`, applied to the finite set `{c}`. That statement
is not proved in the Library, so it is a hypothesis of the theorems here.

## Results

- `regularNear_singleton A p c`: `regularNear A p {c} = classFilter p c`.
  The neighbourhoods of the set `{c}` are those of the point `c`
  (`nhdsSet_singleton`). So the filter used by the ordinary Shalika laws at
  one class is the class filter.
- `geometricAt_classFilter A p hL c`: under `hL : OrdinaryShalikaLaws`,
  the local dual `geometricAt A (classFilter p c)` is
  `supportedOn A p {c}`, the distributions supported on the class. This is
  the first conjunct of `OrdinaryShalikaLaws` for `{c}`.
- `isGerm_shalikaProjection A p hL c`: under `hL` and finite dimensionality
  of `LocalTests A (classFilter p c)`, the Shalika projection
  `shalikaProjection A p {c}` is a germ representative at `c`. The proof
  takes the conjunct of `OrdinaryShalikaLaws` saying that every Shalika
  representative is a germ representative. It applies that conjunct to
  `shalikaProjection A p {c}`, which is a Shalika representative by another
  conjunct, and it transports the finiteness instance and the conclusion
  along `regularNear_singleton`.
- `shalikaGerm A p c` (definition): `shalikaProjection A p {c}`, the
  family of Shalika projections at the single classes.
- `isGerm_shalikaGerm A p hL hfin c`: the conclusion of
  `isGerm_shalikaProjection` at every class, with `hfin` the hypothesis of
  `centralEpsilon_construction`. With `g = shalikaGerm A p` it supplies the
  hypothesis `hg` of
  `centralEpsilon_construction`, `centralEpsilon_of_ordinaryGerms` and
  `centralEpsilon_of_stableGerms`. Here `A` is the test space
  `centralCompactTests O Z ζ S`.
