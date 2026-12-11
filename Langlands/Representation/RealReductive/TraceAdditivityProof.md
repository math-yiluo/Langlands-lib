# Additivity of integrated traces

Module: `Langlands.Representation.RealReductive.TraceAdditivityProof`, namespace
`Langlands.RealReductive` (helpers in `Langlands.RealReductive.TraceAdditivity`).

This module proves `Langlands.RealReductive.TraceAdditivityStatement R` as the theorem
`traceAdditivity R`. Let `R` be a real reductive group of inner type, `μ` a measure on `G`
(as the subgroup `⊤`), and `f` a test function. For a Hilbert representation `V`,
`HasTraceOn V.action ⊤ μ f c` (module `IntegratedOperator`) says that there is a trace-class
operator `π(f)` with trace `c` and `π(f) x = ∫ f(g) V(g) x dμ(g)` for every vector `x`, the
integrand being integrable. The statement
has three clauses. Traces are additive along a closed invariant subspace and its quotient. They
agree on admissible representations with equivalent Harish-Chandra modules. And there is an
additive map `trace` on the Grothendieck group of finite-length Harish-Chandra modules that sends
the class of the Harish-Chandra module of every admissible `V` with trace-class `π(f)` to the
trace of `π(f)`. The second clause is Knapp, *Representation Theory of Semisimple Groups*
(1986), Proposition 10.5, printed p. 336 (PDF p. 350), for representations whose operators
`π(f)` are trace class. The first clause is elementary operator theory (module
`TraceSubquotient`). The third is derived here from the first two and the Jordan–Hölder
theorem.

The proof uses neither that `μ` is a Haar measure nor the smoothness and compact support of `f`.
They enter the statement only as context for the trace-class hypotheses.

## Declarations

In namespace `Langlands.RealReductive.TraceAdditivity`:

- `IsRealization R μ f Y c`: some admissible Hilbert representation `V`, with a Harish-Chandra
  module structure `(ρ, dπ)`, has Harish-Chandra module equivalent to `Y`
  (`GKModule.IsEquivalent`) and `HasTraceOn V.action ⊤ μ f c`.
- `hcTrace R μ f Y`: some `c` with `IsRealization R μ f Y c` if there is one (by choice), and `0`
  otherwise.
- `hcTrace_eq hR hc`: if `IsRealization R μ f Y c`, then `hcTrace R μ f Y = c`. Two realizations
  of `Y` are admissible with equivalent Harish-Chandra modules, so their traces agree by
  `hasTraceOn_eq_of_isEquivalent` (module `TraceInfinitesimalEquivalence`). This is where inner
  type is used.
- `hcTrace_congr hR Y Y' hY`: `hcTrace` is constant on equivalence classes.
- `hasTraceOn_eq_zero V hzero hc`: if the Harish-Chandra space of `V` is zero, the trace is `0`.
  The Harish-Chandra space is dense (`dense_harishChandraSpace`), so `V.Space` is zero, and so is
  `π(f)` (`operatorTrace_zero`).
- `factorSum_hcTrace hR n`: let `V` be admissible with Harish-Chandra module `X` for `(ρ, dπ)`,
  and `s` a composition series of `X` from `⊥` to `⊤` of length `n`. If
  `HasTraceOn V.action ⊤ μ f c`, then `factorSum (hcTrace R μ f) X s = c`.

In namespace `Langlands.RealReductive`:

- `traceAdditivity R : TraceAdditivityStatement R`.

## Proof

- First clause: `hasTraceOn_subquotient` (module `TraceSubquotient`) with `H = ⊤`.
- Second clause: `hasTraceOn_eq_of_isEquivalent` (module `TraceInfinitesimalEquivalence`).
- Third clause: `exists_addMonoidHom_factorSum` (module `GKCompositionFactorSum`), applied to
  `τ = hcTrace R μ f` and `hcTrace_congr`, gives `Θ` on the Grothendieck group. For `V` as in
  the statement, `gkCompositionSeries` gives a composition series `s` of its Harish-Chandra
  module `X` from `⊥` to `⊤`. Then `Θ [X] = factorSum (hcTrace R μ f) X s`, and this equals the
  trace of `π(f)` by `factorSum_hcTrace`.

`factorSum_hcTrace` is proved by induction on `n`, for all `V` at once.

- `n = 0`: then `⊥ = ⊤`, so the Harish-Chandra space is zero. The trace is `0` by
  `hasTraceOn_eq_zero`, and the sum is empty.
- `n + 1`: let `U` be the term of `s` before `⊤` and `t` the series `s` without its last step,
  from `⊥` to `U`. The factor sum of `s` is that of `t` plus `hcTrace` of the last factor
  `⊤ / U` (`Fin.sum_univ_castSucc`). Let `S` be the closure of `U` in `V`. Module
  `HilbertSubquotient` gives the admissible representations `subRep` on `S` and `quotientRep`
  on its quotient, with the inclusion and the quotient map
  (`restrictSubIncl`, `quotMap`). `hasTraceOn_subquotient` splits `c = a + b` with `a` the trace
  on `subRep` and `b` the trace on `quotientRep`.
  - `exists_intertwiner_subRep` gives an injective intertwiner from the Harish-Chandra module of
    `subRep` into `X` with range `U`. Pulling `t` back along it (`seriesComap`) gives a series of
    length `n` from `⊥` to `⊤` with the same factor sum (`factorSum_seriesComap`). The induction
    hypothesis for `subRep` gives the value `a`.
  - `exists_intertwiner_quotientRep` gives a surjective intertwiner from `X` onto the
    Harish-Chandra module of `quotientRep` with kernel `U`. So `⊤ / U` is equivalent to the
    latter (`isEquivalent_quotientOf`). Then `quotientRep` realizes `⊤ / U` with trace `b`, so
    `hcTrace` of the last factor is `b` (`hcTrace_congr`, `hcTrace_eq`).
