# The local monodromy at a place is the restricted generic monodromy

Laumon (1987), (2.2.1), pp. 155–156: for a closed point `x` of a smooth curve and a sheaf `F`,
the local monodromy is the stalk `F_η̄` with the action of the Galois group `G_x` of the
henselian trait `X_(x)`. For a lisse sheaf on a dense open this is the restriction of the
action of `π₁` of the open along `G_x → π₁`. This module proves the corresponding first clause of
`BoundaryStalkInertiaStatement` (module `Langlands.Correspondence.Laumon.BoundaryMonodromy`), for
every place, without the hypotheses on the base field, the curve or the place used by the other
clauses.

Let `C` be an integral scheme, `U` a nonempty open, `F` a lisse sheaf on `U`, `W` a nonempty
open, `K = K(C)`, `Ω = SeparableClosure K`, and `Q` any ideal of the integral closure of `Γ(C, W)`
in `Ω`, with decomposition field `K_Q = placeDecompositionField C W Q`.

- `boundaryMonodromyRestrictionEquiv C U ℓ W F Q` is an equivalence of
  `Langlands.FiniteRepresentation`s from `boundaryMonodromy C U ℓ W F Q` to the restriction of
  `genericMonodromy C U ℓ F` along Mathlib's `AlgEquiv.restrictScalarsHom K`.
- `boundaryMonodromy_restriction` states its existence, in the form of the first clause of
  `BoundaryStalkInertiaStatement`.

## Proof

The punctured henselian neighbourhood `henselianPoint C U W Q` is by definition
`Spec K_Q → Spec K → U`, the second arrow being `curveGenericPoint C U`, and `Ω` is a
separable closure of both `K` and `K_Q` (`intermediateField_isSepClosure`). So the
equivalence is `fieldMonodromyCompRestrictionEquiv` of
`Langlands.Correspondence.Laumon.FieldMonodromyRestriction`, applied to the field extension
`K_Q/K` inside `Ω`, to the morphism `curveGenericPoint C U` and to `F`. It identifies the
monodromy of the pullback of `F` along the composite with the restriction of the monodromy of
the pullback of `F` to `Spec K`, which is `genericMonodromy C U ℓ F`.

Both declarations depend only on `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`.
