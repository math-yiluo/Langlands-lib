# Assembling the λ-adic comparison from its inputs

`lambdaAdicComparisonReduction` proves `LambdaAdicComparisonReductionStatement`
(module `Langlands.Geometry.LambdaAdicComparisonInputs`). That statement says
that the eight input statements imply `LambdaAdicComparisonStatement`.

The proof fixes a setting of `LambdaAdicComparisonStatement`. This means a
finite field \(k\), an algebraic closure \(\Omega\), coefficients
\(\mathcal O\) and \(K\), a prime \(\ell\) with \(\operatorname{char}k\ne\ell\),
and a presentation `P`. It forms the two instances on the characteristic of
\(\Omega\) by the same terms as the target. Then:

1. `CoherentComparisonStatement`, applied to `PreservesLisse 𝒪`,
   `LevelUnitsIso P Ω` and `AmbientBounded P Ω`, gives realization data `D`
   and a `CohomologyStalkComparison P D` called `C`. The three hypotheses come
   from `LisseInverseImageStatement`, `LevelUnitsIsoStatement` and
   `AmbientBoundedStatement`.
2. The structure `ComparisonData P` is built with `realization := D`. Its
   fields `cohomologyIso`, `cohomologyPullback`, `cohomologyEndomorphism`,
   `cohomologyTrace`, `stalkIso` and `stalkPullback` are the fields of `C`
   with the same names.
3. `cohomologyNegative` and `stalkOffZero` come from
   `CohomologyNegativeStatement` and `StalkOffZeroStatement`, applied to the
   proof `D.bounded`. The realization in those predicates is
   `realizationFunctor P X (D.bounded X)`, which is `D.realize X` by
   definition.
4. `finiteDimensional` and `eventuallyZero` come from
   `CohomologyFiniteDimensionalStatement` and
   `CohomologyEventuallyZeroStatement`.

The proof does no mathematics beyond this assembly.
