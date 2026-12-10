# The archimedean segment square from the restricted cocycle relation

This module proves that the restricted cocycle relation of Mœglin–Waldspurger §I.1 (1)
implies the square through `N_σ` of their §I.11 (i), for `GL_N(ℝ)` and `GL_N(ℂ)`:

```lean
theorem segmentQuotientFactorizationStatement_of_restrictedCocycleStatement
    (hC : RestrictedCocycleStatement) : SegmentQuotientFactorizationStatement
```

For one field this is `segmentQuotientFactorizationFor_of_restrictedCocycleFor S`, which takes
`RestrictedCocycleFor F S` to `SegmentQuotientFactorizationFor F S`. Both statements are in
`Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs`, with the
notation `A₂ = N(w, w'π', w'λ'(t))`, `A₄ = N(σw, w'π', w'λ'(t))`, the realization `E(t)` of
`I(J, t)` and `N_σ` presented by the `Q` with `den₆ • Q.num = Q.den • (num₆ ∘ E)`.

## Origin

MW §I.11 (i), p. 641, gives a meromorphic family `N_σ(t)` that makes the square commute, as an
identity of meromorphic families in `t`. As a family, `N_σ` is `N(σ, ww'π', ww'λ'(t)) ∘ E(t)`
read on `I(J, t)`, and the square comes from the cocycle relation of §I.1 (1),
`N(σ, ww'π', ww'λ'(t)) ∘ N(w, w'π', w'λ'(t)) = N(σw, w'π', w'λ'(t))`. Where the four families
`A₂`, `A₄`, `N(σ, ww'π', ww'λ'(t))` and `N_σ` are all holomorphic, dividing the cleared
relations by the denominators gives `N_σ(t) h = A₄(t) f` whenever `E(t) h = A₂(t) f`.
`SegmentQuotientFactorizationFor` asks for this at every point where only `A₂`, `A₄` and
`N_σ` are holomorphic. The Lean proof reaches those points by continuity in `t`, computed in
the compact picture.

## The general lemma

`value_eq_value_of_cleared_cocycle` states the square for presentations of arbitrary block
shapes. Its data are presentations `P₂ : ρ → ρ₃`, `P₆ : ρ₃ → ρ₄`, `P₄ : ρ → ρ₅` and
`Q : J → ρ₄` along parameter maps `μ`, `λ₁`, `λ₃`, `λ₄`, `λ₅` of `t ∈ ℂ^ι`, and maps of
`(𝔤, K)`-modules `E(t) : I(J, μ t) → I(ρ₃, λ₃ t)`. It assumes:

- `E(t)` is given on compact charts by one linear map `e`, and every `E(t)` is injective;
- the blocks of `ρ₃` are admissible;
- the values of `P₂` lie in the image of `E(t)` wherever `den₂(t) ≠ 0`;
- the cleared cocycle relation `den₄ • num₆ ∘ num₂ = (den₂ den₆) • num₄` and the clearing
  relation `den₆ • Q.num = Q.den • (num₆ ∘ E)` hold at every `t`, as functions on `GL_N(F)`;
- the target parameter maps `λ₄` and `λ₅` are continuous.

Then at every `t₀` with `den₂(t₀)`, `den₄(t₀)` and `Q.den(t₀)` nonzero, `E(t₀) h = P₂(t₀) f`
implies `Q(t₀) h = P₄(t₀) f` as functions on `GL_N(F)`.

The proof fixes `g ∈ GL_N(F)` and compares the two sides at `g`.

1. *Compact pictures.* The compact restrictions of `I(J, μ t)` form one subspace `V₀` for all
   `t`, by `changeExponents` and `compactRestriction_changeExponents`. On `V₀` the chart map
   `e` is injective, because `E(t₀)` and `compactRestriction` are. So there is a linear map
   `r'` from the charts of `ρ₃` to the charts of `J` with `r'(e x) = x` for `x ∈ V₀`
   (`LinearMap.exists_leftInverse_of_injective`).
2. *Moving `f`.* For each `t`, `f_t = changeExponents f` lies in `I(ρ, λ₁ t)` and has the same
   compact chart `φ` as `f`. Wherever `den₂(t) ≠ 0`, some `h_t` satisfies
   `E(t) h_t = P₂(t) f_t`. Its chart is `den₂(t)⁻¹ • r'(chartNum₂(t) φ)`, which does not
   depend on the choice of `h_t`. At `t₀` the same formula holds for `h` itself.
3. *Two explicit functions of `t`.* Write `g = q k` with `q` in the parabolic subgroup of the
   target shape and `k` unitary (`exists_parabolic_mul_unitary`). By
   `apply_parabolic_mul_unitary` and `MeromorphicFamily.compactRestriction_value`,
   `(Q(t) h_t)(g)` equals
   `G₁(t) = χ₄(t) · Q.den(t)⁻¹ · den₂(t)⁻¹ · Q.chartNum(t)(r'(chartNum₂(t) φ))(k, m)`, with
   `χ₄(t)` the inducing character at the Levi part `m` of `q`. In the same way
   `(P₄(t) f_t)(g)` equals `G₂(t) = χ₅(t) · den₄(t)⁻¹ · chartNum₄(t) φ (k', m')`. At `t₀`
   these are the two sides of the claim.
4. *The square on a dense set.* Where all four denominators are nonzero, the cleared
   relations give `Q(t) h_t = P₄(t) f_t`, so `G₁(t) = G₂(t)`. This set is open and dense,
   since each denominator is entire and not identically zero
   (`Langlands.Analysis.SeveralComplex.dense_ne_zero`).
5. *Continuity at `t₀`.* The inducing characters are continuous in `t`
   (`continuous_inducingCharacter_parameter`), and the inverse denominators are continuous at `t₀`.
   The charts `chartNum₂(t) φ` lie in one finite-dimensional space
   (`MeromorphicFamily.exists_finiteDimensional_chartNumerator_range`, which uses
   admissibility of `ρ₃`). By `differentiable_apply_of_mem_finiteDimensional_functionSpace`, which
   interpolates at finitely many points (`RealLeviProducts.exists_interp`),
   `t ↦ Q.chartNum(t)(r'(chartNum₂(t) φ))(k, m)` is entire. So `G₁` and `G₂` are continuous
   at `t₀`, and `eq_of_continuousAt_of_eqOn_dense` gives `G₁(t₀) = G₂(t₀)`.

## The segment data

`segmentQuotientFactorizationFor_of_restrictedCocycleFor` applies `RestrictedCocycleFor F S`
with the blocks `ρ = w'π'`, the permutations `w` and then `σ`, the parameter map `λ` and the
presentations `P₂` of `A₂`, `P₆` of `N(σ, ww'π', ww'λ'(t))` and `P₄` of `A₄`. Its blocks are
irreducible and admissible because each is one of the `π_i`. Then it applies the general lemma
with `E` and `e` from the hypotheses. The image hypothesis
`range E(t) = range A₂(t)` supplies the lifts in step 2. The parameter maps are continuous
(`continuous_segmentParameter`, `continuous_permutedParameter`).

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
Sup. (4) 22 (1989), 605–674. See §I.1 (1), printed p. 607, for the cocycle relation and §I.11,
Proposition (i) and its proof, printed pp. 640–641, for the square through `N_σ`.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
