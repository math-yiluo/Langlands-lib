# Reduction of the archimedean segment diagram to its inputs

## Statement

`SegmentDiagramReductionStatement` is the implication

```lean
UnitaryHolomorphyStatement →
  RestrictedCocycleStatement →
  SegmentRealizationStatement →
  SegmentQuotientFactorizationStatement →
  SegmentDiagramAtPointStatement →
  SegmentDiagramStatement
```

Its conclusion is Mœglin–Waldspurger's §I.11 Proposition for `GL_N(ℝ)` and
`GL_N(ℂ)` (`SegmentDiagramStatement`). It has five hypotheses.

- `UnitaryHolomorphyStatement` gives the holomorphy and nonvanishing of
  normalized operators on unitary blocks in the region of Proposition I.10.
- `RestrictedCocycleStatement` gives the cocycle relation of §I.1 (1) for
  families restricted along a parameter map, with denominators cleared at
  every point.
- `SegmentRealizationStatement` gives the realization `E(t)` of `I(J, t)` as
  the image of `N(w, w'π', w'λ'(t))`.
- `SegmentQuotientFactorizationStatement` gives the commutativity through
  `N_σ`.
- `SegmentDiagramAtPointStatement` supplies the image equality and the
  holomorphy of `A₄` and `N_σ` at `s` from §I.11 (ii).

## Origin of the implication

This follows MW's proof of §I.11, pp. 640–643. The realization supplies `E`
with the properties required by `SegmentDiagramFor`.

(i) Commutativity. Where the six families are holomorphic, the two triangles
`A₃ = A₂ ∘ A₁` and `A₅ = A₄ ∘ A₁` follow from the restricted cocycle relation
along `λ'`. Dividing by the nonzero denominators gives the relation between
the values. The square `N_σ(t) h = A₄(t) f` for `E(t) h = A₂(t) f` is the
factorization input.

(ii) Holomorphy at `s`. Condition (a) is the hypothesis of Proposition I.10 for
`π'` at `λ'(s)`. The Lean form of Proposition I.10 takes a presentation of each
block as a product of twisted Speh blocks. Here each `π_i` is a product of
discrete series twisted by exponents with `|v| < 1/2`. Each discrete series
`δ` is itself the Speh block `J(δ, 0, 0)`, the quotient of the one-block
induction `I(δ, 0)`. Proposition I.10 then makes
`N(w', π', ·)`, `N(ww', π', ·)` and `N(σww', π', ·)` holomorphic at `λ'(s)` with
nonzero values. The map `λ'` is complex affine, so the pulled-back numerator and
denominator satisfy the holomorphy conditions. The pulled-back denominator
is nonzero at `s` and consequently on a dense set by the identity theorem.
The restricted presentation is regular at `s` with the same value.
This gives holomorphy at `s` of `A₁`, `A₃` and `A₅`. `A₂` is
holomorphic everywhere by the realization. The point input gives holomorphy of
`A₄` and `N_σ` at `s`, and the equality of the images of `A₂(s)` and `A₃(s)`.
Combined with `range E(s) = range A₂(s)`, the latter is the surjectivity of
`A₃(s)` onto `E(s)(I(J, s))`.

Nonvanishing of `N_σ(s)`. Suppose `N_σ(s) = 0`. For every `f`, `A₂(s) f` lies
in the range of `E(s)`, say `A₂(s) f = E(s) h`, and the factorization square gives
`A₄(s) f = N_σ(s) h = 0`. So `A₄(s) = 0`, and then `A₅(s) = A₄(s) ∘ A₁(s) = 0`.
For `A₁` and `A₅` one may choose the restricted values supplied by Proposition
I.10. The resulting equality `A₅(s) = 0` contradicts the nonvanishing of
`N(σww', π', ·)` at `λ'(s)`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.1 (1), printed p. 607, for
the cocycle, §I.8, printed pp. 633–634, for the parameter maps and
realization, §I.10, Proposition, printed p. 639, for regularity and
nonvanishing, and §I.11, Proposition and proof, printed pp. 640–643, for the
diagram and image assertions.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
