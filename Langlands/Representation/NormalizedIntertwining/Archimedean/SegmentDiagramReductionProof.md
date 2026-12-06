# Proof of the reduction of the archimedean segment diagram

`segmentDiagramReduction : SegmentDiagramReductionStatement` proves that
Mœglin–Waldspurger's §I.11 Proposition for `GL_N(ℝ)` and `GL_N(ℂ)`
(`SegmentDiagramStatement`) follows from Proposition I.10
(`UnitaryHolomorphyStatement`), the restricted cocycle relation
(`RestrictedCocycleStatement`) and the three inputs `SegmentRealizationStatement`,
`SegmentQuotientFactorizationStatement` and `SegmentDiagramAtPointStatement`.
It applies `segmentDiagramFor_of_inputs` once for `ℝ` and once for `ℂ`.

## Auxiliary results

* `smul_eq_of_cocycle`: in a space of linear maps, from `a • X = (b c) • Y` with
  `a, b, c ≠ 0` it follows that `(c⁻¹ b⁻¹) • X = a⁻¹ • Y`.
* `value_comp_of_restrictedCocycle`: for restricted presentations `Q₁, Q₂, Q₃`
  as in `RestrictedCocycleFor` with nonzero denominators at `t`, the value of
  `Q₂` at `t` composed with the value of `Q₁` at `t` is the value of `Q₃` at `t`.
  The proof divides the cleared relation of `RestrictedCocycleFor` by the three
  denominators.

## The proof of `segmentDiagramFor_of_inputs`

Fix the data and hypotheses of `SegmentDiagramFor F S`.

1. The realization input gives holomorphy of `A₂ = N(w, w'π', w'λ'(t))` at every
   `t`, and the family `E` with its chart map, injectivity and ranges. These are
   the first three properties required of `E`.
2. Commutativity (i). The triangles `A₃ = A₂ ∘ A₁` and `A₅ = A₄ ∘ A₁` (as
   functions on `GL_N(F)`) come from `value_comp_of_restrictedCocycle` along
   `λ'`, with `(σ, σ') = (w', w)` and `(w', σw)`. The square
   `N_σ(t) h = A₄(t) f` for `E(t) h = A₂(t) f` is the factorization input
   applied to `E`.
3. Holomorphy at `s`. The map `λ' : t ↦ w'⁻¹λ(t)` is complex affine, hence
   entire: before the permutation, the coordinate at block `c` of segment `i` is
   `k_i/2 - c + t_i` (`segmentParameter`; MW §I.8, p. 633), a constant plus a
   coordinate of `t`. The Lean proof checks `Differentiable ℂ λ'` coordinatewise.
   For example, for one segment of length two and `w' = 1`,
   `λ'(0) = (1/2, -1/2)`, so `λ'` is not linear. Each `π_i` is
   presented by discrete series `δ_l`, each of which is the Speh block
   `J(δ_l, 0, 0)` by `isSegmentQuotient_self_zero`, so the hypotheses of
   `UnitaryHolomorphyFor` hold for the blocks `π'` with the same `ε`. Condition
   (a) is its inequality at `λ'(s)`. For each permutation `τ` it gives a
   presentation of `N(τ, π', ·)` regular at `λ'(s)` with nonzero value, and
   `exists_restricted_regular` restricts it along `λ'` to a presentation regular
   at `s` with the same value. This gives holomorphy at `s` of
   `A₁ = N(w', π', ·)`, `A₃ = N(ww', π', ·)` and `A₅ = N(σww', π', ·)`, the last
   with a nonzero value. `A₂` is holomorphic at `s` by step 1. The point input
   gives holomorphy at `s` of `A₄` and of `N_σ` for the family `E`.
4. Image at `s`. By the point input, every value of `A₃` at `s` has the same
   image as a value of `A₂` at `s`, which is the range of `E(s)`. This gives both
   inclusions between the image of `A₃(s)` and `E(s)(I(J, s))`.
5. `N_σ(s) ≠ 0`. If a value `N_σ(s)` were zero, then for every `f`, writing
   `A₂(s) f = E(s) h`, the square of step 2 at `s` gives `A₄(s) f = N_σ(s) h = 0`.
   So `A₄(s) = 0`, and by the second triangle at `s` the value of `A₅` from step 3
   is `A₄(s) ∘ A₁(s) = 0`, a contradiction.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674: §I.10, p. 639; §I.11, Proposition and
proof, pp. 640–643. [Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
