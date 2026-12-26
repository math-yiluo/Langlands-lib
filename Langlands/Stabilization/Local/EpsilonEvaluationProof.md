# Height components of a geometric distribution

`Epsilon.epsilonEvaluation` proves `EpsilonEvaluationStatement`, the pairing
used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4, pp. 976–977, to evaluate almost compact classes on geometric
distributions. Its two conjuncts are `evaluation` and `evaluationGerm`. The
proof uses `OrbitalChart.eval_component` and `OrbitalChart.eval_ofCompact` from
the module `OrbitalExtensionProof`.

## One component at each class

`Parameters.height_near` states that the regular heights equal `P.height y`
near `y`, by local constancy of the height and `P.factor`. For a distribution
`δ` at `y`, `Parameters.wrong_height` shows that every component form
`δ.comp (M.orb.component a)` with `a ≠ P.height y` is zero. By
`eval_component` the orbital values of a component at height `a` vanish near
`y`, and `δ` annihilates such a compact class. Induction over the finite sums
in `supportedOn` gives `Parameters.finite_components`: for every distribution
in `supportedOn M.orb.compact p Set.univ` only finitely many component forms
are nonzero.

## Existence

`Parameters.onGeometric` sums the component forms over all heights on the
subspace `supportedOn M.orb.compact p Set.univ`. Finite support makes the sum
linear. `Parameters.exists_evaluation` extends this linear map from the
subspace to all of `Dist M.orb.compact` (`LinearMap.exists_extend`). At a
distribution at `y` the sum reduces to the single term at `P.height y`, so the
extension satisfies `IsEvaluation`.

## Formulas for every evaluation

Let `R` satisfy `P.IsEvaluation R`.

- `IsEvaluation.regular`: the regular evaluation at `i` is a distribution at
  `p i`. By `eval_component` and `P.factor`, its composite with the component at
  `P.height (p i)` is the almost compact evaluation at `i`.
- `IsEvaluation.on_class`: for a compact class `f` and a distribution `δ` at
  `y`, the component of `ofCompact f` at `P.height y` agrees with `f` near `y`,
  by `eval_component` and `eval_ofCompact`. Hence
  $R(\delta)(\mathrm{ofCompact}\,f)=\delta(f)$.
- `evaluation` proves by induction over the finite sums in
  `supportedOn M.orb.compact p Set.univ` the finite support of the component
  forms, the formula $R(\delta)=\sum_a \delta\circ\mathrm{component}_a$ and the
  agreement with `δ` on compact classes.

## The ordinary germ identity

`IsEvaluation.on_region` shows that for a set of parameters on which the
height is constantly `a`, every `R δ` with `δ` supported there equals
`δ.comp (M.orb.component a)`. In `evaluationGerm` fix `x` and `y`. By the
neighborhood description of `nearClasses` in `Weighted.OrdinaryShalikaLaws`,
nearby distributions are supported on the neighborhood
`{z | P.height z = P.height y}` of `y`. The ordinary Shalika projection at `y`
takes values in `geometricAt M.orb.compact (regularNear M.orb.compact p {y})`.
Since `𝓝ˢ {y} = 𝓝 y`, this filter is `classFilter p y`. Hence both `R (g δ) x` and `R δ x` are computed
with the component of `x` at `P.height y`. The testwise Shalika identity of the
projection for this compact class gives `R (g δ) x = R δ x` near `y`.
