# Ordinary and slice characters

The definitions in `Langlands.RealReductive` implement D5.2 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
`GlobalTestFunction R` is the complex subspace of smooth, compactly supported
functions on `G`. Smoothness uses the exponential atlas of `R`.
`HasGlobalTrace π μG f c` uses `HasTraceOn` on the top subgroup, with the
measure transported from `G` by the subgroup inclusion. It requires a bounded
operator given by vectorwise integration of `f(g) π(g)`, trace class with trace
`c`. The ordinary `character π μG f` takes this trace value and uses zero when
the trace graph is empty.

`HasGlobalCharacter R π μG` requires Haar measure, a trace at every ordinary
test, and complex linearity and continuity of the trace functional. In each
exponential chart a Mathlib test function on the open chart target pulls back
to the chart source and extends by zero to `G`. Continuity on these local test
spaces uses Mathlib's locally convex inductive-limit topology. Smooth
partitions of unity on the manifold give the ordinary distribution condition
from these chart-local conditions.

For `G = GLₙ(ℝ)`, the real-valued tests of
`Langlands.Archimedean.realHilbertCharacter` identify with the real-valued
ordinary tests in the open matrix model. On a complex test `φ₁ + iφ₂`, the
integrated operator is `T φ₁ + i T φ₂`. Complex linearity of the trace gives the
ordinary character from the two real-test values.

`HasSplitCharacter R π χ` is scalar action by `χ` on `R.splitComponent`. For
split action by `χ⁻¹`, `sliceCharacter π χ μ₀` evaluates a test covariant by `χ`
by integrating over `R.zeroGroup` and taking the trace. Its trace interpretation
uses the trace-class domain of `integratedOperator`.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), §X.1,
  printed pp. 333–334, gives the ordinary character distribution. Source ID
  `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
- R. E. Kottwitz, *On the λ-adic Representations Associated to Some Simple Shimura Varieties* (1992),
  (4.1), printed p. 660, uses the slice trace with inverse character action.
  Source ID `kottwitz-1992-lambda-adic-simple-shimura`, PDF SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
