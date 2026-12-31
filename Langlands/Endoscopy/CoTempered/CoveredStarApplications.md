# Component-tempered one-block tests in the scalar applications

This module states four application types and a transport implication. All are
conditional. It supplies neither the analytic comparisons nor a proof of the
applications. The one-block calculation on component-tempered tails is specified
in `ComponentStarRows`, and the two distinguishing examples in `ComponentHNT`.

## Source and scope

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.10, pp. 29–33, in particular Theorem 1.10.5(2),
is the setting for the scalar conclusion. See Hypothesis 6.1.1, p. 103,
Lemma 6.2.1, p. 104, Lemma 6.3.2, pp. 107–108, Definition 6.4.1 and Lemma
6.4.2, pp. 109–110, Lemma 6.4.3 and Theorem 6.5.1, pp. 113–118, and
Corollary 6.5.2 and the opening of §7, pp. 118–119. The reductions explain
why one successful test per inducing occurrence suffices at a maximal
induction. The tables, degree cut, model hypotheses and two choices of tests
are internal ways of organizing this implication. The alternatives do not
assert that the comparison hypotheses are automatically available.

## Range of the one-block premise

For `PacketCoordinates.InRange G x` the group is `G` or has strictly lower
degree, and the parameter is co-tempered. There is no lower degree bound
on the residual group. For `p.t = 1`, `Presentation.balance` reads
$\deg(x)=\deg(p.\mathrm{residual})+2\dim(\mathrm{gl})$.
`Presentation.boundary` forbids a first block of dimension one beside
`Index.splitEven 0`. It puts no such restriction beside `Index.splitEven 1`.
The ordinary determinant condition and `StandardRange.pairDet` preserve the
determinant under adding a hyperbolic pair. `TrivialEndpoint` concerns degree
zero. `StarBounded.presentation` retains the parabolic data, and
`Operators.Realizes` asks for a splitting and compatibility of pairings.
It imposes no extra integrability condition. The application quantifies over
realized counts, with `StarComponentInputs.compatible` providing existence
in range. These observations concern the range tests, and do not construct
a packet table or verify all analytic hypotheses for a local field.

* In Example 4.4.7(1), p. 92, the two distinct quadratic characters give
  the degree pattern $4=2+2\cdot1$. All blocks have both lengths one.
  The ambient tempered key is also co-tempered. The residual parameter
  $\chi'\oplus\chi'$ is of good type, so removing bad blocks from that
  residual parameter cannot eliminate the plane. See also Example 4.4.1,
  p. 89, for the split torus in the orthogonal convention.
* The split example with $\chi\boxtimes S_1\boxtimes S_2$ gives
  $6=2+2\cdot2$. The Arthur factor prevents temperedness of the ambient
  parameter, while its Deligne factors are trivial. Even length leaves the
  split-plane tail unchanged. Thus excluding tempered ambient keys, even
  if done separately, would not solve the problem.
* A test solely on `p.residual.G` would miss smaller tails of a standard
  module. Even the central induction at odd length can create a plane.
  For instance the pair of $\chi\boxtimes S_1\boxtimes S_3$ with its dual
  in split degree six gives a dimension-three block beside split degree
  zero, allowed by `boundary`. Its single central segment has dimension one,
  so its central induction from degree zero has group split $O_2$. Here the
  inducing tail is trivial and the selected tail needs the component test.

## Which comparisons are affected

| Consumer | Effect of the range and of the change |
| --- | --- |
| `StarSourceFieldStatement`, `StarPresentationFieldStatement`, `StarFieldEquationStatement`, `StarFieldTestsStatement` | `StarStandardRow.standard` and `StarCommonField.Rows` still ask for the full-centre version at the inducing tail. `StarSource.tempered`, the selection, `HNTRealization` and `StarData.tempered` also use the old predicates. The parameter tests on keys give no such assertion on representations. `ComponentOneDiagram` and `ComponentStarFieldTestsStatement` supply a different implication at the very same count. |
| `StarStage`, `StarFieldComparisons` | `source` and `existence` in the former and `standard` in the latter are actual inputs. `mixed` in the latter is conditional on an existing selection. A vacuous comparison for such selections cannot produce the inducing standard row. |
| `StarOrderedApplicationStatement`, `StarPowerApplicationStatement`, `StarMatchedApplicationStatement`, `StarFieldApplicationStatement` | The one-block range allows the examples. The independent `L.TemperedInput G` already demands `TemperedSubset` for every tempered key through degree `G.degree`, including the split plane at these bounds. These remain restricted implications. Use the component packet assumptions of the applications below for these examples. |
| `StarComponentApplicationStatement`, `StarDirectApplicationStatement` | `ComponentTemperedInput` uses `ComponentTemperedSubset` on packet labels. `StarComponentInputs` retains that convention on the cut. Neither condition changes `StarOneDiagram.standard`. Both one-block ranges still include the examples. |
| `OrderedScalarApplicationStatement`, `OrderedChartApplicationStatement` | The lower claims and `ComponentEarly` use the component convention. The tempered-parameter premise of `EvenAction` concerns determinant twist. Neither this premise nor a choice of charts excludes either example from the one-block quantifier. |
| `StarFamilyApplicationStatement` | Its final `StarOneDiagram` and `StarTestsAt` have the same issue. In a family application the family comparisons used to obtain the direct models must be placed on the original side of the choice if unavailable globally. The ordered chart type below is the interface for that substitution. |

There are further restrictions inside the original recursive calculation.
`StarDirectStepsStatement` produces packet steps for `StarPacketCase`, already
marked using the old language. A particular choice of `StarDirectModels` or
`StarSegmentModels` is a family of comparisons. For example,
`JacquetField.ofRow` requests `StarStandardRow` and `ExistenceInputs` at a
retained smaller presentation. `JacquetRetained.Smaller.strict` only decreases
the residual degree, and `StarRetainedLineStatement` identifies the cuspidal
label conditional on the row. `GoodPartReduction` uses standard data after
deletion, and `MixedStandard` also uses the old standard-module predicate.
The starting group being large does not establish integrability for all such
tails. Conversely `MixedPlane.diagonalMembers` in `MixedPlaneDegree` gives
the ordinary `TemperedMembers` conclusion for **its two diagonal keys** using
`BinaryTempered`, `BinaryBound` and a strict degree estimate. This does not
estimate the group of the tail of an arbitrary standard module.
`InitialPlaneStatement`, `InitialPlaneLeviStatement` and `StarHeadPlaneStatement`
concern building the plane from rank one over the trivial endpoint.
`InitialBinaryTestsStatement` gives character lines upon restriction. None of
these supplies full-centre temperedness for a character on a plane retained
as the residual group of a larger induction.

## Exact substitutions in the applications

Let `R = StarBounded.cut G.degree L`, `F = StarBounded.field G.degree A` and
`U' = StarBounded.family U`. Keep `StarComponentInputs R G U'` as antecedent.
In each case replace the separate request for `models` and the request for
`StarOneDiagram R F N` by the following single consequent, for every `x` in
range, presentation `p` with `p.t = 1`, and count `N` realized by `R.ops`.

```lean
StarDiagramCoverage R F N models
```

This means `(models ∧ StarOneDiagram R F N) ∨ ComponentOneDiagram R F N`.
The left disjunct retains the **whole** model predicate, including its own
universal quantifiers. If a necessary recursive comparison is missing, one
can use the right disjunct even at all counts. On that side the price is the
explicit component existence inputs, packet realizations, specialized diagram
and (⋆) for the highly non-tempered summands. These are mathematical inputs,
not consequences asserted here of the old recursive steps. The diagram uses
the same paired operator, Fourier choices and quotient of gamma factors. The
criterion reverts to `LocalGroup.Tempered` away from `AbelianIndexTwo`.

| New statement, named by adding `Covered` to the original | Model predicate and other changes |
| --- | --- |
| `CoveredStarComponentApplicationStatement` | Use `StarSegmentModels R G F U' W`. Retain the component, ordered normalization, transfer, joint, power and initial implications. Add the component existence, field test and distinguished reduction implications described below. The output remains `StarDistinguishedAt` in range and `Scalar` at the target. |
| `CoveredStarDirectApplicationStatement` | Use `StarDirectModels R G F U' W`. Retain the direct steps, row and power lemmas, add the same three implications, and replace `StarUncutStatement` by `CoveredStarUncutStatement`. The first output is now `CoveredStarTestsAt L A x` in range. |
| `CoveredOrderedScalarApplicationStatement` | Use `StarDirectModels R G F U' W` with the ordered universes. Keep all leading implications, lower and early hypotheses, operator data and `ChartAnalysis` on the supplied chart. Change the first output as for the direct application. |
| `CoveredOrderedChartApplicationStatement` | Make the same substitution with the family conjugation coordinates, `PreservesReflection` and `SelectedTests` on charts respecting the reflections. These chart conditions are unchanged. |

All four statements retain `StarDistinguishedAt L x` throughout the range
and `(L.ops G.extension).Scalar (G.key ψ)` for every co-tempered $\psi$.
`CoveredStarUncutStatement` formulates the transport of the test disjunction
on a bounded key. Only the cutoff proofs on occurrences need to be forgotten
when reading tests back on the original table. Underlying groups, labels,
parabolics, operators and field representatives agree. A global implication
for `StarTestsAt` alone does not handle choices varying between counts.

The first two applications keep the `StarComponentLemmas` package for the
original branch and common comparisons. `ComponentHNTExistenceStatement` and
`ComponentStarFieldTestsStatement` use the existing one-block comparison
and give the other route to distinguishedness under ambient multiplicity one.
`StarDistinguishedReductionStatement` takes that common conclusion together
with the packet, chart, normalization and swap inputs. Thus there is no need
to manufacture `HasStarTests` for the component branch to feed `DiagramStages`
in the older reduction packaged in `StarComponentLemmas.reduction`. The two
ordered statements, like their originals, state the resulting implication
without these intermediate lemmas as additional antecedents.
