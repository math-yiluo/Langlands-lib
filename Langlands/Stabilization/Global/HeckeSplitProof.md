# Main and proper traces in the comparison: proof

`Langlands.Stabilization.Global.heckeSplit` proves
[`HeckeSplitStatement`](HeckeSplit.md), the expansion of the invariant side
after Arthur, *The Endoscopic Classification of Representations*, Corollary
3.3.2, p. 145, into a main term and proper terms at a fixed level $S$, radius
$t$ and image class $c$. The proof combines the hypotheses of the statement
(`FixedRadiusStatement`, `HeckeJointStatement`, `HeckeOrdinaryStatement`,
`HeckeLevelsStatement` and `HeckeDiscreteStatement`) with the data in
`H.AtRadius J t I`. It contains no new analysis. The work is to put the
hypotheses in the form those statements expect, and to show that an empty
proper selection gives a zero trace.

Throughout, $T$ is the fibre `J.fibre (q ∘ classOf) t c` and $f$ is a test at
level $S$.

## Two forms of the same test

The fields of `H.AtRadius` and the definitions `H.main`, `H.proper` and
`H.joint` use the integrability proof `H.test (includeLevel f)` of the included
test. `HeckeJointStatement` uses one integrability proof `test f` for each test
$f$ at level $S$. The proof uses `HeckeLevi.levelTest`, the theorem that `f.val`
is integrable, obtained from `H.test (includeLevel f)`. The two functions are
equal by definition (`includeLevel_val`). Lean's definitional unfolding through
`mainOp`, `piDisc` and `coefficient` at these two forms is very slow, so the
change is made explicitly by congruence lemmas in the namespace
`Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete`. Each lemma says
that an operator or number depends on the integrability proof only through the
test function: `mainOp_test_congr`, `piDisc_test_congr`,
`trace_proper_test_congr`, `coefficient_test_congr` and `atRadius_test_congr`.
Each one is proved by substituting the equality of functions and then `rfl`. In
the namespace `HeckeLevi`, `main_eq`, `proper_eq` and `joint_eq` rewrite
`H.main`, `H.proper` and `H.joint` as the trace integrals and the height-zero
coefficient taken at `H.levelTest f`. Elaborating `proper_eq` needs a raised
heartbeat limit of 1000000.

## The comparison

`HeckeJointStatement` is applied with the Levi datum `H.B`, the proper terms
`H.terms S` and the integrability family `H.levelTest`. Its hypotheses are
`H.central` and `H.theta`, the field `omega` of `H.AtRadius`, the two
expansions `ExpandsAt X.V I R` and `Expands X.V I R C`, and the remaining
fields of `H.AtRadius`. These fields are the main and proper absolute bounds,
the fixed-radius formula, the spherical eigenrelations and the finiteness after
projection to outside families. Each is converted to the `levelTest` form by
the congruence lemmas above. For each $f$, and for $q$ and $c$, the conclusion
gives four things:

- the joint coefficients over $T$ sum to `X.component q C c (includeLevel f)`;
- the main trace integrals over $T$ are absolutely summable;
- for each regular class $j$, the proper trace integrals over $T$ are
  absolutely summable;
- the component equals the sum of the main integrals plus
  $\sum_j d_j \sum_{a\in T} \mathrm{proper}_j(f,a)$.

Rewriting with `main_eq`, `proper_eq` and `joint_eq` turns these into the
clauses of `H.Comparison` with $M(f)=\sum_{a\in T}$ `H.main J f a`. In
particular, the last item becomes
`X.component q C c (includeLevel f) = M f + H.remainder J T f`. The
`HasSum` clause for the main series follows from its absolute summability.

**Endoscopic side.** Let `B.ClassIdentity q C C'` hold and let $g$ match $f$.
Evaluate the class identity at level $S$, at the matching pair and at $c$ as
an equality of finitely supported functions (`DFunLike.congr_fun`). After
`Finsupp.finsetSum_apply` and `Finsupp.smul_apply`, its left side is
`X.component q C c (includeLevel f)` and its right side is the endoscopic sum.
Rewriting the left side with the splitting above gives the last clause.

## Empty proper selections

`H.EmptyProper J T` says that for every pair $a\in T$ and every regular class
$j$ the selection `(selected (J.label a) X.U.K S H.B (H.terms S)).selected j.1`
is empty. The closed span of an empty selection is the zero subspace
(`selectedSpan_eq_bot_of_eq_empty`: the supremum over the empty family is
$\bot$, and $\bot$ is closed). The proper component of `piDisc` at $j$ acts on
this span, so it acts on a subsingleton space. That operator is $0$, and its
trace is $0$ by `operatorTrace_zero`
(`operatorTrace_eq_zero_of_subsingleton` and
`operatorTrace_selectedSpan_of_eq_empty`). Hence every integrand of
`H.proper J f j a` vanishes (`HeckeLevi.proper_eq_zero`), every series in
`H.remainder J T f` is zero, and the remainder is zero
(`HeckeLevi.remainder_eq_zero`).

## The ordinary case

Assume `Subsingleton A`, `H.Ordinary`, and `D : HeckeDiscrete X` with
`D.level S J.good = J`, `D.Covers q t c` and trace class on the global fibre.
Substituting `D.level S J.good` for $J$ puts the comparison in the form
`HeckeDiscreteStatement` uses. That statement, with `HeckeLevelsStatement`,
gives a unique $R_0$ with `D.IsTrace q t c R₀`, and the equivalence of
`D.IsTrace` with `D.AtLevels`. So $R_0$ also satisfies `D.AtLevels`. At level
$S$, `D.AtLevels` gives
$\sum_{a\in T}\operatorname{tr}(\text{ordinaryOp}(f,a)) = R_0(f)$.

The first clause of `HeckeOrdinaryStatement` is applied with `H.B`,
`H.central`, `D.ordinary`, `D.omega S J.good` and the components of
`H.Ordinary`. It identifies each main trace integral, taken at
`H.levelTest f`, with $\operatorname{tr}(\text{ordinaryOp}(f,a))$. With
`main_eq` this gives $\sum_{a\in T}$ `H.main J f a` $=R_0(f)$ for every $f$.
Thus the linear form $f\mapsto R_0(f)$ restricted to level $S$ is the main term
$M$ of the first part, and `H.Comparison` with $M(f)=R_0(f)$ follows from the
comparison already proved. So $R_0$ satisfies the three conditions.
Uniqueness: any $M$ satisfying them satisfies `D.IsTrace`, so $M=R_0$ by the
uniqueness from `HeckeDiscreteStatement`.

## Declarations

Public, in the namespace `Langlands.Stabilization.Global`:
`heckeSplit`, `operatorTrace_eq_zero_of_subsingleton`,
`selectedSpan_eq_bot_of_eq_empty`, `operatorTrace_selectedSpan_of_eq_empty`,
`includeLevel_val`, and `HeckeLevi.levelTest`, `HeckeLevi.main_eq`,
`HeckeLevi.proper_eq`, `HeckeLevi.joint_eq`, `HeckeLevi.proper_eq_zero`,
`HeckeLevi.remainder_eq_zero`. In the namespace
`Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete`:
`mainOp_test_congr`, `piDisc_test_congr`, `trace_proper_test_congr`,
`coefficient_test_congr` and `atRadius_test_congr`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeSplit` (the statement, `HeckeLevi` and
  its `AtRadius`, `Comparison`, `EmptyProper`, `remainder` and `Ordinary`).
  Through its imports it provides the hypotheses' statements
  `FixedRadiusStatement` (module `Langlands.Stabilization.Spectral.FixedRadius`),
  `HeckeJointStatement`, `HeckeOrdinaryStatement`, `HeckeLevelsStatement` and
  `HeckeDiscreteStatement` (modules `HeckeJoint`, `HeckeOrdinary`,
  `HeckeLevels` and `HeckeDiscrete` of `Langlands.Stabilization.Global`).
- `Langlands.Analysis.OperatorTraceProof` (`operatorTrace_zero`).
