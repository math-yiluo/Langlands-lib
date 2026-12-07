# Reduction of the archimedean segment diagram at a point to its inputs

## Statement

`SegmentDiagramAtPointReductionStatement` is the implication

```lean
UnitaryHolomorphyStatement →
  RestrictedCocycleStatement →
  SegmentRealizationStatement →
  SegmentImageAtPointStatement →
  SegmentQuotientHolomorphyStatement →
  SegmentDiagramAtPointStatement
```

Its conclusion is Mœglin–Waldspurger's §I.11, Proposition (ii) at a point `s`, for
`GL_N(ℝ)` and `GL_N(ℂ)` (`SegmentDiagramAtPointStatement`): the equality of the images of
`A₂(s)` and `A₃(s)`, and the holomorphy at `s` of `A₄` and of `N_σ`. It has five hypotheses.

- `UnitaryHolomorphyStatement` gives the holomorphy and nonvanishing of
  normalized operators on unitary blocks in the region of Proposition I.10.
- `RestrictedCocycleStatement` gives the cocycle relation of §I.1 (1) for
  families restricted along a parameter map, with denominators cleared at
  every point.
- `SegmentRealizationStatement` gives the holomorphy of
  `A₂ = N(w, w'π', w'λ'(·))` at every point (and the realization `E(t)` of `I(J, t)`).
- `SegmentImageAtPointStatement` gives the inclusion of the image of `A₂(s)` in
  the image of `A₃(s)` under conditions (a) and (c).
- `SegmentQuotientHolomorphyStatement` gives the holomorphy of `A₄` and `N_σ` at
  `s` from condition (b), the holomorphy of `A₂` at every point, the holomorphy of
  `A₁ = N(w', π', λ'(·))`, `A₃` and `A₅` at `s`, and that inclusion.

The notation is that of `SegmentDiagramAtPointFor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramPointInputs`.

## Origin of the implication

This follows MW's proof of §I.11 (ii), pp. 641–643, which reduces the assertion to
the surjectivity of `N(ww', π', λ'(s))` and then argues as in §I.8, p. 634.

Condition (a) is the hypothesis of Proposition I.10 for `π'` at `λ'(s)`. Each `π_i`
is a product of discrete series twisted by exponents with `|v| < 1/2`, and each
discrete series `δ` is the Speh block `J(δ, 0, 0)` of length one. Proposition I.10
then makes `N(τ, π', ·)` holomorphic at `λ'(s)` for every `τ`. The parameter map `λ'`
is complex affine, so restricting a presentation regular at `λ'(s)` along `λ'`
gives a restricted presentation regular at `s` (its denominator is nonzero at `s`,
hence on a dense set). This gives holomorphy at `s` of `A₁ = N(w', π', λ'(·))`,
`A₃` and `A₅ = N(σww', π', λ'(·))`.

- The inclusion of the image of `A₃(s)` in the image of `A₂(s)`: for values of `A₂`
  and `A₃` at `s` and the regular value of `A₁` at `s`, the restricted cocycle
  relation for `(w', w)` along `λ'` gives `A₃(s) = A₂(s) ∘ A₁(s)` after division by
  the three nonzero denominators.
- The reverse inclusion is `SegmentImageAtPointStatement`.
- The holomorphy of `A₄` and `N_σ` at `s` is `SegmentQuotientHolomorphyStatement`,
  applied with condition (b), the holomorphy of `A₂` everywhere from the
  realization, the holomorphy of `A₁`, `A₃` and `A₅` at `s` above, and the inclusion
  of images.

Condition (b) is used only in this last step, as in MW's Lemma I.8.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.1 (1), printed p. 607, for the
cocycle, §I.8, printed pp. 633–634, for the realization and the right-inverse
argument, §I.10, Proposition, printed p. 639, for regularity, and §I.11,
Proposition and proof, printed pp. 640–643.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
