# Coordinates of functionals on the inducing space of a principal series

Let \(P\) be a `KPPrincipalSeriesCharacter` of the \(n\)-fold cover of \(\mathrm{GL}_{r+1}(F)\), with
\(n\ne0\) in \(F\). Its inducing space `P.torusRepresentation` is the space of functions \(v\) on
the covered torus \(\tilde T\) with \(v(hm)=\omega'(h)v(m)\) for \(h\) in the inducing subgroup
\(\Omega\) = `P.subgroup`, where \(\omega'\) = `P.character`. The value \(v(m)\) is the torus
evaluation `P.torusEvaluation m v`. This file constructs delta vectors on the cosets of \(\Omega\),
shows that the inducing space is finite-dimensional, and expands vectors and functionals in terms
of delta vectors and torus evaluations.

The covered torus is of Heisenberg type and \(\Omega\) is a Lagrangian subgroup
(`isHeisenbergType_leviPreimage_singletons`, `isLagrangian_of_isMaximalCommutative`). This is the
setting of `Langlands.Covering.KazhdanPatterson.HeisenbergSmoothInduction`, from which the
finite-dimensionality and the delta function at the identity coset come.

## Structure of the inducing subgroup

- \(\Omega\) is normal in \(\tilde T\) (`KPPrincipalSeriesCharacter.subgroup_normal`, in
  `Langlands.Covering.KazhdanPatterson.KPSimpleTestVector`); this is used in the expansions below.
- `subgroup_finiteIndex hn`: \(\Omega\) has finite index, since it contains the centre, which has
  finite index.
- `finiteDimensional_torusRepresentation hn`: the inducing space is finite-dimensional
  (`finiteDimensional_smoothInduced_lagrangian`).

## Delta vectors

- `ext_torusEvaluation`: two vectors with the same torus evaluations are equal.
- `torusEvaluation_smul_eq`, `torusEvaluation_sum`: torus evaluations commute with scalars and
  finite sums.
- `torusDeltaOne hn`: the vector supported on \(\Omega\) and equal to \(\omega'\) there
  (`lagrangianDelta`, smooth by `lagrangianDelta_mem_smoothVectors`).
- `torusDelta hn P x`: the right translate \(\delta_x\) of `torusDeltaOne` by \(x^{-1}\).
  `torusEvaluation_torusDelta` gives \(v_y(\delta_x)=\omega'(yx^{-1})\) when \(yx^{-1}\in\Omega\)
  and \(0\) otherwise. The variants `_of_mem`, `_of_not_mem` and `_self` (\(\delta_x(x)=1\)) state
  the cases. `torusEvaluation_torusDelta_ne_zero_iff` says the value at \(y\) is nonzero exactly
  when \(yx^{-1}\in\Omega\).
- `torusDelta_mul_left`: \(\delta_{hx}=\omega'(h)^{-1}\delta_x\) for \(h\in\Omega\).

## Expansions

Fix representatives \(x_q\) = `q.out` of the cosets \(q\in\tilde T/\Omega\).

- `eq_sum_torusDelta`: every vector satisfies \(v=\sum_q v(x_q)\,\delta_{x_q}\). At \(y\) only the
  coset of \(y\) contributes, and \(v(y)=\omega'(yx_q^{-1})v(x_q)\) there.
- `eq_zero_of_forall_torusDelta`: a functional that vanishes on every delta vector is zero.
- `torusEvaluationDual x` is the torus evaluation at \(x\) as an element of the dual space
  (`torusEvaluationDual_apply`), and `eq_sum_torusEvaluationDual` expands every functional as
  \(\ell=\sum_q\ell(\delta_{x_q})\,\mathrm{ev}_{x_q}\).

## Provenance

The decomposition of the inducing space of a genuine principal series into lines on the cosets
of the maximal abelian subgroup is the starting point of Kazhdan and Patterson, *Metaplectic
forms*, Section I.3 (printed pp. 76–77), where the Whittaker functionals on the principal series
are indexed by \(\tilde T/\Omega\). The delta function at the identity coset and the
finite-dimensionality come from
`Langlands.Covering.KazhdanPatterson.HeisenbergSmoothInduction`.
