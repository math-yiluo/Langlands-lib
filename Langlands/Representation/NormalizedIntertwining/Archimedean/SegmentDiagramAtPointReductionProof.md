# Proof of the reduction of the archimedean segment diagram at a point

`segmentDiagramAtPointReduction` proves `SegmentDiagramAtPointReductionStatement`. It
applies `segmentDiagramAtPointFor_of_inputs` to the real and complex components of the
five hypotheses.

`segmentDiagramAtPointFor_of_inputs` proves `SegmentDiagramAtPointFor F S` from
`UnitaryHolomorphyFor F S`, `RestrictedCocycleFor F S`, `SegmentRealizationFor F S`,
`SegmentImageAtPointFor F S` and `SegmentQuotientHolomorphyFor F S`. The steps are:

1. The realization gives the holomorphy of `A₂ = N(w, w'π', w'λ'(·))` at every point.
2. The parameter map `λ'` is complex affine, hence differentiable.
3. Proposition I.10 applies to `π'` at `λ'(s)`. Its hypothesis on `λ'(s)` is condition
   (a). The required presentation of each block `π'_j` as a product of twisted Speh
   blocks is the given presentation of the corresponding `π_i` by discrete series
   `δ_l[v_l]`: each `δ_l` is its own segment quotient of length one
   (`isSegmentQuotient_self_zero`). This makes `N(τ, π', ·)` holomorphic at `λ'(s)`
   for every `τ`.
4. `exists_restricted_regular` restricts the presentations regular at `λ'(s)` along
   `λ'`, giving restricted presentations `Q₁`, `Q₃`, `Q₅` of
   `N(w', π', λ'(·))`, `A₃ = N(ww', π', λ'(·))` and `A₅ = N(σww', π', λ'(·))` whose
   denominators are nonzero at `s`.
5. `SegmentImageAtPointFor` with conditions (a) and (c) gives the inclusion of the image
   of every value of `A₂` at `s` in the image of every value of `A₃` at `s`.
6. `SegmentQuotientHolomorphyFor`, applied to condition (b) and to steps 1, 4 and 5
   (the holomorphy at `s` of `N(w', π', λ'(·))`, `A₃` and `A₅` comes from `Q₁`, `Q₃`,
   `Q₅`), gives the holomorphy of `A₄` and `N_σ` at `s`.
7. For the inclusion of the image of a value `P₃.value s` of `A₃` in the image of a value
   `P₂.value s` of `A₂`, `value_comp_of_restrictedCocycle` (the restricted cocycle relation
   for `(w', w)` along `λ'`, divided by the denominators of `Q₁`, `P₂`, `P₃`, all nonzero
   at `s`) gives `P₃.value s = P₂.value s ∘ Q₁.value s`. So `P₃.value s f` is the image of
   `Q₁.value s f` under `P₂.value s`.

Condition (b) is used only as a hypothesis of `SegmentQuotientHolomorphyFor` in step 6.
The hypotheses of the two point inputs are taken from those of `SegmentDiagramAtPointFor`
and from steps 1–5.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674, §I.1 (1), printed p. 607, §I.8, printed
pp. 633–634, §I.10, printed p. 639, and §I.11, printed pp. 640–643.
