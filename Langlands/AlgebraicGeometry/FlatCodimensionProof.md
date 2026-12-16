# Codimension bounds under flat morphisms

`Langlands.AlgebraicGeometry.flatCodimension.{u}` proves exactly
`Langlands.AlgebraicGeometry.FlatCodimensionStatement.{u}` from the module
`Langlands.AlgebraicGeometry.SchemeCodimension`. For schemes `P` and `X` in
universe `u` and a flat morphism `p : P ⟶ X`, it gives both conclusions of
the statement:

- for every point `x` of `P`, `Order.coheight (p x) ≤ Order.coheight x`;
- for all sets `S` of points of `X` and `T` of points of `P` with
  `T ⊆ p ⁻¹' S`, `schemeCodim S ≤ schemeCodim T`.

The order on the points of a scheme is Mathlib's specialization preorder,
`a ≤ b ↔ b ⤳ a`: the larger point is the generalization. So
`Order.coheight x` is the supremum of the lengths of strict chains of
generalizations starting at `x`, the Krull dimension of the local ring at
`x` by Mathlib's `AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`. No
hypothesis beyond flatness is used. The proof uses no axioms other than
`propext`, `Classical.choice` and `Quot.sound`.

## The order-theoretic lemma

`coheight_apply_le_of_lift` holds for an arbitrary map `f : α → β` between
preorders. It assumes that `f` is monotone and that for every `a` and every
`b` with `f a ≤ b` there is `a'` with `a ≤ a'` and `f a' = b`. It concludes
`Order.coheight (f a) ≤ Order.coheight a`.

The proof shows, by induction on the natural number `n`, that
`n ≤ coheight (f a)` implies `n ≤ coheight a` for every `a`; the inequality
of extended natural numbers then follows from
`ENat.forall_natCast_le_iff_le`. The case `n = 0` is trivial. If
`n + 1 ≤ coheight (f a)`, then `coheight (f a)` is not at most `n`, so
Mathlib's `Order.coheight_le_coe_iff` supplies `b > f a` with
`n ≤ coheight b`. The lifting hypothesis gives `a' ≥ a` with `f a' = b`. The
inequality `a ≤ a'` is strict: `a' ≤ a` would give `b = f a' ≤ f a` by
monotonicity, contradicting `f a < b`. The induction hypothesis applied to
`a'` gives `n ≤ coheight a'`, and `Order.coheight_add_one_le` gives
`coheight a' + 1 ≤ coheight a`, hence `n + 1 ≤ coheight a`.

## Application to flat morphisms

`coheight_apply_le_of_flat` applies the lemma to the map on points of a flat
morphism `p : P ⟶ X`. Monotonicity is continuity: a specialization
`b ⤳ a` maps to `p b ⤳ p a` (`Specializes.map` with `p.continuous`). The
lifting hypothesis is Mathlib's `AlgebraicGeometry.Flat.generalizingMap`:
a flat morphism is a generalizing map, so every generalization `b` of
`p a` is `p a'` for some generalization `a'` of `a`. In the order this says
exactly that `p a ≤ b` lifts to `a ≤ a'` with `p a' = b`.

`flatCodimension` then derives the locus bound by infima. For `y ∈ T` the
hypothesis `T ⊆ p ⁻¹' S` gives `p y ∈ S`, so
`schemeCodim S ≤ coheight (p y) ≤ coheight y`. Taking the infimum over
`y ∈ T` gives `schemeCodim S ≤ schemeCodim T`; for empty `T` the right side
is `⊤` and the bound is immediate.
