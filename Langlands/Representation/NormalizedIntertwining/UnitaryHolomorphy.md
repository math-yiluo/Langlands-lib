# Holomorphy of normalized intertwining operators for unitary blocks

## Statement

`UnitaryHolomorphyStatement` says the following. Let `π_1, …, π_m` be irreducible,
admissible and unitarizable representations of the blocks of `B`, and let `ε ≤ 1`. Suppose
that every `π_j` is isomorphic to a normalized block induction
`(F.canonicalTopologicalData.normalizedProductInductionFunctor C).obj τ` of
representations `τ_k` each of which is either
- a Speh representation `S` of a Library `Classification.SpehDatum` (`IsSpeh`), or
- a complementary induction `d.complementaryInduced S α` of a Speh representation, with
  `0 < α < 1/2` and `ε ≤ 1 - 2α`.

These are the two kinds of the Library's `Classification.IsTadicBuildingBlock`, with the
bound on `α` added. Let `σ ∈ S_m` and `s ∈ ℂ^m` with `Re(s_i - s_j) > -ε` for all `i < j`.
Then `N(σ, π, ·)` is holomorphic at `s` and every value of it at `s` is nonzero.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`N(σ, π, s)`, their presentations, holomorphy and values are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.10, Proposition, printed p. 639. MW write an irreducible unitary `π`, after
  Tadić [T], Theorem A(ii), and Vogan [V3], as
  `J(δ_1, -b_1, b_1)[v_1] × ⋯ × J(δ_k, -b_k, b_k)[v_k]` with `δ_i` square-integrable,
  half-integers `b_i ≥ 0` and `-1/2 < v_i < 1/2`, put `e(π) = 2 inf_i (1/2 - |v_i|)`, and
  prove: if `Re(s_i - s_j) > -inf_h e(π_h)` for all `i < j`, then `N(σ, π, ·)` is
  holomorphic at `s` and `N(σ, π, s) ≠ 0`. The proof (pp. 639–640) reduces to Lemma I.8 (ii).
- M. Tadić, *Classification of unitary representations in irreducible representations of
  general linear group (non-archimedean case)*, Ann. Sci. ÉNS (4) 19 (1986), Theorem A.
- D. A. Vogan, *The unitary dual of GL(n) over an archimedean field*, Invent. Math. 83
  (1986), as cited by MW.

## Remarks

- A Speh block contributes `v = 0`, hence `1 - 2|v| = 1`, and a complementary block with
  exponent `α` contributes `v = ±α`. So the hypotheses say exactly `ε ≤ inf_h e(π_h)` for
  the given presentations, and the conclusion under `Re(s_i - s_j) > -ε` for all such `ε`
  is MW's proposition (take `ε = inf_h e(π_h)`).
- The presentation is a hypothesis, so the statement does not depend on the uniqueness of
  Tadić's parameters. The Library's `TadicUnitaryDualExhaustion` states that every
  irreducible unitarizable representation has such a presentation without the bound on
  `α`.
- This module states the property and does not prove it.
