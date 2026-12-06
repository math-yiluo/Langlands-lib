# Holomorphy of the archimedean normalized intertwining operators for unitary blocks

## Statement

`UnitaryHolomorphyStatement` is the conjunction of `UnitaryHolomorphyFor ℝ realParameterSystem`
and `UnitaryHolomorphyFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its parameter
system `S`, `UnitaryHolomorphyFor F S` says the following. Let `a ∈ Fˣ`, let
`π_1, …, π_m` be blocks of a block shape `B` of `N` that are irreducible, admissible and
unitarizable (`IsIrreducibleAdmissible`, `S.IsUnitarizable`: the Library's
`IsRealUnitarizableGKModule` or `IsComplexUnitarizableGKModule` of the block's
`(𝔤, K)`-module), and let `ε ≤ 1`. Suppose that
for every `j` there is a product presentation `π_j ≅ J_1[v_1] × ⋯ × J_q[v_q]`
(`IsProductPresentation` of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations`) with real
`v_l`, in which

- `|v_l| < 1/2` and `ε ≤ 1 - 2|v_l|`, and
- `J_l` is MW's `J(δ_l, -k_l/2, k_l/2)` (`IsSegmentQuotient (J l) δ k hd h (-k/2)`) for an
  irreducible admissible discrete series `δ_l` of `GL_{d_l}(F)` in the sense of MW §I.3
  (`IsDiscreteSeriesBlock S δ t` for some `t`) and some `k_l ≥ 0`, `(k_l + 1) d_l` being
  the size of the `l`-th block of the presentation.

Let `σ ∈ S_m` and `s ∈ ℂ^m` with `Re(s_i - s_j) > -ε` for all `i < j`. Then `N(σ, π, ·)`
for the additive character `ψ_a` is holomorphic at `s` (`IsNormalizedHolomorphicAt S a`)
and every value `A` of it at `s` (`IsNormalizedValue S a`) is nonzero.

The blocks, presentations, holomorphy and values, and the operators `N(σ, π, s)` are those
of the modules `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.10, printed p. 639. MW write an irreducible unitary representation `π` of
  `GL_N(F)`, after Tadić [T], Theorem A(ii), and Vogan [V3], as
  `J(δ_1, -b_1, b_1)[v_1] × ⋯ × J(δ_k, -b_k, b_k)[v_k]` with discrete series `δ_i`,
  half-integers `b_i ≥ 0` and real `v_i` with `-1/2 < v_i < 1/2`, these terms being unique
  up to order, and put `e(π) = 2 inf_i (1/2 - |v_i|)`. Proposition: if
  `Re(s_i - s_j) > -inf_h e(π_h)` for all `i < j`, then `N(σ, π, ·)` is holomorphic at `s`
  and `N(σ, π, s) ≠ 0`. The proof (pp. 639–640) concatenates the presentations of the
  `π_j`, shows that the behaviour of `N(σ, π, ·)` at `s` is that of an operator
  `N(σ'', J, ·)` at `0` for the induced representation of the segment quotients, in the
  situation of §I.8, and concludes by Lemma I.8 (ii).
- D. A. Vogan, *The unitary dual of GL(n) over an archimedean field*, Invent. Math. 83
  (1986), MW's [V3], the classification used for archimedean `F`.
- M. Tadić, *Classification of unitary representations in irreducible representations of
  general linear group (non-archimedean case)*, Ann. Sci. ÉNS (4) 19 (1986), Theorem A,
  cited by MW together with [V3].

## Remarks

- With `b_l = k_l / 2`, the hypotheses say exactly `ε ≤ inf_h e(π_h)` for the given
  presentations, since `e(π_j) = inf_l (1 - 2|v_l|)`. The conclusion under
  `Re(s_i - s_j) > -ε` for every such `ε` is MW's proposition (take `ε = inf_h e(π_h)`;
  the bound `ε ≤ 1` holds for it).
- The presentation is a hypothesis, so the statement does not depend on the existence or
  uniqueness of the parameters in Vogan's classification.
- MW's §I.10 treats archimedean and non-archimedean `F` alike; this module is the case
  `F = ℝ` and `F = ℂ`.
- This module states the property and does not prove it.
