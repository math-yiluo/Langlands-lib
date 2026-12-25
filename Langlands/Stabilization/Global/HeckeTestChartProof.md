# The adelic tests in the coordinate of the twist: proof

`Langlands.Stabilization.Global.heckeTestChart` proves
[`HeckeTestChartStatement`](HeckeTestChart.md). The statement compares the
global Hecke space `X.D.space` of the module `Hecke`, the domain of Arthur's
(3.2.3) (*The endoscopic classification of representations*, §3.2,
pp. 134–136), with the twisted adelic tests `T.Test` of the module
`Spectral.AdelicCharacter`, used for the spectral identity of Mœglin and
Waldspurger (*Stabilisation de la formule des traces tordue*, vol. 2,
X.8.1 (2), p. 1241). The comparison is internal to the two Lean descriptions,
and so is the proof.

`HeckeLevelsStatement` and `AdelicUnitTestStatement` are premises of the
statement. The proof applies these premises. It does not use the proofs of
these statements in the Library.

## The chart

Fix a stage `X`, an adelic twist `T` and adelic levels `K` with
`X.TestChart T K`. Write \(A\) for the adelic points of `X.G`, \(\theta\) for
`X.D.θ`, \(K_\infty\) for the infinite compact `X.D.K` and
\(\iota_\infty,\iota_f\) for `ofInfinite` and `ofFinite`. The proof uses these
clauses of the chart:

* `central`: the central subgroup `X.D.X` is trivial;
* `compact`: `T.K = X.D.K`;
* `infinite`: the sets \(\{\theta(\iota_\infty k)\}\) and
  \(\{\iota_\infty k\}\), for \(k\in K_\infty\), coincide;
* `finite`: a continuous homomorphism \(\varphi\) of the finite adelic group
  with \(\theta(\iota_f x)=\iota_f(\varphi x)\).

The clauses `theta` and `level` are not used.

## The central character

`HeckeStage.TestChart.coe_eq_one`: every element of `X.D.X` is the identity,
by `central` and `Subgroup.mem_bot`. Hence `HeckeStage.TestChart.chi_eq_one`:
\(\chi(z)=\chi(1)=1\) for every \(z\), which is the first conclusion.

## Rows and columns of the two actions

For a function \(f\) on \(A\) the proof uses two matrices indexed by
\(K_\infty\times A\):
\[
  M_r(k,x)=f(x\,\theta(\iota_\infty k)),\qquad
  M_l(k,x)=f((\iota_\infty k)^{-1}x^{-1}).
\]
`HeckeStage.finite_rows_iff_columns` says that the span of the rows
\(x\mapsto M(k,x)\) is finite dimensional if and only if the span of the
columns \(k\mapsto M(k,x)\) is.

* The column of \(M_r\) at \(x\) is the function in the second clause of
  `HeckeData.HasBound`. By `HeckeStage.TestChart.range_right` the set of rows
  of \(M_r\) equals the set of right translates
  \(x\mapsto f(x\,\iota_\infty k)\), \(k\in\) `T.K`: by `infinite` each
  \(\theta(\iota_\infty k)\) is some \(\iota_\infty k'\) and conversely, and
  `compact` moves \(k'\) between `X.D.K` and `T.K`.
* The column of \(M_l\) at \(x\) is the function in the first clause of
  `HeckeData.HasBound`, taken at \(x^{-1}\). By
  `HeckeStage.TestChart.range_left` the set of rows of \(M_l\) equals the set
  of right translates of \(x\mapsto f(x^{-1})\) by \(\iota_\infty k\),
  \(k\in\) `T.K`, since \((x\,\iota_\infty k)^{-1}=(\iota_\infty k)^{-1}x^{-1}\).

The rows are exactly the families of translates whose spans
`IsInfiniteSubgroupFiniteFunction` bounds for \(f\) and for
\(x\mapsto f(x^{-1})\).

## From the Hecke space to the tests

`HeckeStage.TestChart.test_of_mem`. Let \(f\) lie in `X.D.space`, with bound
\(b\).

* Smoothness is the same condition on both sides.
* Compact support modulo the trivial central subgroup puts the support of
  \(f\) inside a compact set \(C\). The adelic group is Hausdorff
  (`AdelicGroupPoints.t2Space`), hence an R1 space, so the closure of the
  support is compact (`IsCompact.closure_of_subset`), which is
  `HasCompactSupport`.
* The open subgroup `b.level` gives the left invariance of
  `IsAdelicTestFunction` by the third clause of `HasBound`.
* The columns of \(M_r\) and of \(M_l\) lie in the finite-dimensional space
  `b.coeff`. So their spans are finite dimensional, hence so are the spans
  of the rows, which are the two finiteness conditions of `T.Test`.

## From the tests to the Hecke space

`HeckeStage.TestChart.mem_of_test`. Let \(f\) satisfy the three conditions of
`T.Test`.

* Compact support modulo `X.D.X`: take the compact set `tsupport f` and the
  central element \(1\).
* Equivariance under `X.D.X` holds because every central element is \(1\) and
  the central character is trivial.
* The two finiteness conditions are statements about the rows of \(M_l\) and
  \(M_r\), so the spans of their columns are finite dimensional. The
  coefficient space of the bound is the supremum of these two spans,
  finite dimensional by `Submodule.finiteDimensional_sup`.
* Let \(L_l\) be the open subgroup of the left invariance in
  `IsAdelicTestFunction` and \(L_r\) the open subgroup of the right invariance
  in `IsAdelicSmoothFunction`. The level of the bound is
  \(K_f\cap L_l\cap\varphi^{-1}(L_r)\), an open subgroup by
  `OpenSubgroup.comap` along the continuous \(\varphi\), and contained in
  \(K_f\).
* The four clauses of `HasBound`: the left coefficient function at \(x\) is
  the column of \(M_l\) at \(x^{-1}\), and the right one is the column of
  \(M_r\) at \(x\). Left invariance under the level follows from
  \(L_l\). For right invariance,
  \(f(x\,\theta(\iota_f k))=f(x\,\iota_f(\varphi k))=f(x)\) since
  \(\varphi k\in L_r\).

## The equivalence and the eventual conditions

Both maps keep the underlying function, so they are mutually inverse by
definition. This gives the equivalence `X.D.space ≃ T.Test` with
`(e f).val = f.val`.

Fix \(f\) in `X.D.space` with a bound \(b\).

* `HeckeLevelsStatement` applies to `X.D` and the levels `X.U.K`, with the
  compatibility `X.levels` of the stage. Its second clause, for \(b\) and the
  empty set of places, gives a finite set \(S\) such that \(f\) lies in
  `X.D.atLevel X.U.K V`, that is `X.Level V`, for every \(V\supseteq S\).
* `AdelicUnitTestStatement` applies to `T` and the compact opens `K.L`, with
  `K.compact` and `K.eventual`. The subgroup `outside K.L ∅` is compact: by
  `K.away_eq ∅` and `Subgroup.coe_map` it is the image of the compact subgroup
  `K.away ∅` under the continuous inclusion of `awayPoints F X.G ∅`. The first
  clause gives `IsUnitOff K.L V f` for every sufficiently large \(V\).
* `eventually_ge_atTop` gives \(X.V\subseteq V\) and \(S\subseteq V\) for every
  sufficiently large \(V\).

The intersection of these three eventual conditions is the last conclusion.

## Declarations

Public, in the namespace `Langlands.Stabilization.Global`:
`heckeTestChart` and the lemmas `HeckeStage.TestChart.coe_eq_one`,
`HeckeStage.TestChart.chi_eq_one`, `HeckeStage.TestChart.range_right`,
`HeckeStage.TestChart.range_left`, `HeckeStage.TestChart.test_of_mem` and
`HeckeStage.TestChart.mem_of_test`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeTestChart`: the statement,
  `HeckeStage.TestChart` and `HeckeStage.finite_rows_iff_columns`. Through its
  imports: `HeckeData`, `HeckeData.space` and `HeckeData.HasBound` (module
  `Langlands.Stabilization.Global.Hecke`), `HeckeStage` (module
  `Langlands.Stabilization.Global.HeckeMatching`), `HeckeLevelsStatement`
  (module `Langlands.Stabilization.Global.HeckeLevels`),
  `AdelicUnitTestStatement` and `IsUnitOff` (module
  `Langlands.Stabilization.Spectral.AdelicUnitTest`), `AdelicTwist.Test`
  (module `Langlands.Stabilization.Spectral.AdelicCharacter`) and
  `AdelicLevels` (module `Langlands.Stabilization.Spectral.AdelicSpectralLabel`).
- The Hausdorff instance `Langlands.Global.AdelicGroupPoints.t2Space` of the
  module `Langlands.Global.AdelicGroupPointTopology`.
- From Mathlib: `Submodule.finiteDimensional_of_le`,
  `Submodule.finiteDimensional_sup`, `OpenSubgroup.comap`,
  `IsCompact.closure_of_subset`, `Subgroup.mem_bot`, `Subgroup.coe_map` and
  `Filter.eventually_ge_atTop`.
