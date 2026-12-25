# The ordinary discrete distribution on one connected component: proof

`Langlands.Stabilization.Global.heckeComponent` proves
[`HeckeComponentStatement`](HeckeComponent.md), the restriction of the
ordinary discrete trace to one connected component (Arthur, *The Endoscopic
Classification of Representations*, §3.2, p. 135). Fix a presentation
`C : HeckeComponent Y X` of the untwisted Hecke stage $X$ on the component
`C.index` of the ordinary site $Y$, and a Hecke test $f$ in `X.D.space`.
Write $D_i$ for `Y.data.component i` and $e$ for the adelic tuple
`C.extend f`. The only estimates used are those that the site supplies at
refinements of its base level (`Y.estimated`) and, in the clause
`OnComponent`, the estimate assumed for the given lift.

## The coordinates of the tuple

`C.extend` is `LinearMap.single` at `C.index` composed with `C.restrict`.
Evaluating the single function gives the first two clauses: the coordinate
of $e$ at `C.index` is `C.restrict f`, and every other coordinate is zero
(`extend_self`, `extend_ne`).

## Realization at finite levels

Let $W$ be a finite set of places. `AdelicDiscrete.eventually_range Y.level e`
says that for every sufficiently large finite set $V$ of places there are a
level $M$ of `Y.data` with $M.V=V$ refining `Y.level` and a tuple $u$ of
level tests with `AdelicDiscrete.extend M u = e`. Combined with
`Filter.eventually_ge_atTop W`, a witness $V$ gives such $M$ and $u$ with
$W\subseteq M.V$ (`exists_level`). This is the argument of
`Diagram.endoscopic_eq_iff_above`.

## The value at the realizing level

`C.invariant t f` is `Y.ordinary t e`, and `Y.ordinary t` is
`AdelicDiscrete.distribution Y.level (Y.estimated t)`. After rewriting $e$ as
`extend M u`, `AdelicDiscrete.distribution_extend` (a definitional equality)
gives `discreteAt Y.data M t u` (`invariant_eq`). Since $M$ and $u$ do not
depend on $t$, this gives the last clause for every radius at once.

## Existence of an estimated lift

Take $M$ and $u$ as above, for $W=\varnothing$, and let $g$ be the level lift
`(M.test C.index).lift (u C.index)`. By `CentralDatum.Level.project_lift`, the
central projection of $g$ is the extension
`(M.test C.index).adelic (u C.index)`, which is the coordinate of
`extend M u = e` at `C.index`, that is `C.restrict f`. Since $M$ refines
`Y.level`, `Y.estimated t M r u` gives the estimates of the level lifts in all
components; at `C.index` it is `C.part.Estimated t g` (`exists_lift`).

## Every estimated lift computes the trace

Let $g$ be a norm-one test on `C.part` whose central projection is
`C.restrict f` and which is estimated at radius $t$ (`onComponent`). Take $M$
and $u$ as above. By definition,
$$\texttt{discreteAt Y.data M t u}=\sum_i D_i.\texttt{discreteAt}\ t\
(M.\texttt{test}\ i)\ (u\ i),$$
and `DiscreteComponent.discreteAt t L h` is the projected trace
`projected t (L.lift h)`.

- Let $i\ne$ `C.index`. Then `(M.test i).adelic (u i)` is the coordinate
  $e_i=0$, and `CentralDatum.Level.adelic_injective` gives $u_i=0$. The level
  lift of $0$ is $0$ by linearity, so the summand is $D_i$`.projected t 0`,
  and the component estimate at level $M$ becomes `Estimated t 0`. The
  projected trace of the zero test vanishes (`projected_zero`): by
  `DiscreteComponent.projected_expansion` it is the sum over `D_i.support t`
  of `aDisc π * π.character dg 0`. Each character value is zero by
  `UnitaryClass.character_smul` with the scalar $0$, the test being traceable
  by `DiscreteComponent.traceable`. Uniqueness of sums then gives $0$.
- At `C.index`, `DiscreteComponent.discreteAt_eq`, which rests on
  `DiscreteComponent.projected_congr`, compares the level lift with $g$: both
  are estimated, and their projections agree since
  $\operatorname{project} g=$ `C.restrict f` $=e_{\mathtt{C.index}}=$
  `(M.test C.index).adelic (u C.index)`.

`Finset.sum_eq_single` therefore gives `C.invariant t f = C.part.projected t g`,
and `DiscreteComponent.projected_expansion` for $g$ gives the character
expansion with the same value.

## Assembly

`heckeComponent` collects `extend_self`, `extend_ne`, `onComponent` with
`exists_lift` for each radius, and for each $W$ the level of `exists_level`
with `invariant_eq` at every radius.

The sum in `discreteAt` is over the finite type `Y.S.G.Index`, with the
`Fintype` instance `Langlands.TraceFormula.Ordinary.componentFintype` used in
its definition; the proof makes this instance local so that
`Finset.sum_eq_single` applies to the same sum.

## Declarations

Public: `Langlands.Stabilization.Global.heckeComponent`.

Private: `projected_zero`, `HeckeComponent.extend_self`,
`HeckeComponent.extend_ne`, `HeckeComponent.exists_level`,
`HeckeComponent.invariant_eq`, `HeckeComponent.exists_lift`,
`HeckeComponent.onComponent`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeComponent` (the statement). Through
  its imports it supplies:
  - `Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete`
    (`eventually_range`, `distribution`, `distribution_extend`);
  - `Langlands.TraceFormula.Ordinary.DiscreteAt` (`discreteAt`,
    `DiscreteSystem.Level.Estimated`);
  - `Langlands.TraceFormula.Ordinary.DiscreteComponent`
    (`projected_expansion`, `discreteAt_eq`, `traceable`);
  - `Langlands.TraceFormula.Ordinary.ProjectedTests` (`project_lift`,
    `adelic_apply`, `adelic_injective`);
  - `Langlands.TraceFormula.Ordinary.DiscreteLinear`
    (`UnitaryClass.character_smul`).
