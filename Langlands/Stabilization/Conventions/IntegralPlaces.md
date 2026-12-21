# Initial integral models in the comparison of places

`Langlands.Stabilization.Conventions.IntegralPlacesStatement` distinguishes
the initial choice of $V$ in Mœglin–Waldspurger VI.1.1 from the ramification
set and from the finite sets used to extend test functions.

## The two finite sets

`arthurGroupSets` expresses the condition on $G$ in Arthur §3.3. A finite
set contains infinity and $G$ is unramified away from it. The cutoffs for
individual tests are treated separately in [TestPlaces](TestPlaces.md).

In VI.1.1 one first chooses $V$ containing $V_{\rm ram}$ for which $G$ and
$\widetilde G$ have models over $\mathfrak o_V$. Write $S$ for the finite
places of $V$. `withModel` uses the actual ring of $S$-integers and
`IntegralModel`, a flat affine group scheme of finite type with its specified
generic identification. We require local finite presentation for the fppf
torsor construction. `mwInitialSets` asks also for a model of the twisted
space as described below. Its comparison with `arthurGroupSets` retains
exactly the extra local tests of [ExceptionalPlaces](ExceptionalPlaces.md)
outside $V$ and this integral model condition. No existence of a suitable
$V$ by spreading out is asserted. The choices of compact subgroups in good
position and their almost-everywhere agreement with the models are subsequent
choices in VI.1.1.

## The role of the origin

MW assumes $\widetilde G(F)\ne\varnothing$. Fix an origin on the generic
fibre and use it to write the right action as $x\cdot g=x\delta(g)$.
For an integral group model $M$, `TwistedIntegralModel M δ` has an fppf
left torsor $P$ under $M$. On each test scheme $T$ with $P(T)$ nonempty,
`TwistedSpace` specifies commuting simply transitive actions on $P(T)$.
The left action is the torsor action and the right action is natural under
pullback. On an empty set of points the action is unique. The generic
identification on all test schemes respects both actions through the given
identification of the generic group. This is the functor of points form of
a model of the bitorsor in the chosen generic chart.

A compatible family of points on all tests is a section. `extendsOrigin`
requires such a section with generic coordinate one. For any integral domain
and fraction field, the statement identifies **existence of a model with
this extra property** with existence of an integral automorphism lifting
$\delta$. The initial model condition itself permits an unpointed torsor.
When $\delta=1$, the trivial torsor is available for every group model and
`mwInitialSets` reduces to admissibility for `mwRam` plus the existence of
the group model alone. This last reduction leaves the local class unchanged.

## Sources

* `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  §3.3 p. 139, unramified group outside $S$.
* `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
  I.1.1 p. 3, twisted space and the automorphism attached to a point.
* `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
  VI.1.1 pp. 591–592, rational point hypothesis, ramification set and
  choice of models over $\mathfrak o_V$.
