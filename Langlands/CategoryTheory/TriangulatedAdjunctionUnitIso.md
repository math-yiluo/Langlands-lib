# Objects at which the unit of an adjunction is invertible

Module `Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso`, namespace
`Langlands.Adjunction`.

Let `adj : F ⊣ G` be an adjunction between categories \(C\) and \(D\), with unit
\(\eta_X : X \to G(F X)\).

## The definition

`unitIsoLocus adj : ObjectProperty C` is the property of an object \(X\) that \(\eta_X\) is an
isomorphism; `unitIsoLocus_iff` states this, and holds by definition. No hypothesis on \(C\),
\(D\) or the functors is needed. The predicate is a separate definition so that a statement can
ask for the unit to be invertible at a given object of a concrete category without mentioning
the components of `adj` itself.

## Closure properties

- **Isomorphisms.** `unitIsoLocus adj` is closed under isomorphisms (an instance of
  `ObjectProperty.IsClosedUnderIsomorphisms`): for \(e : X \cong Y\), naturality of the unit gives
  \(\eta_Y = (G F)(e) \circ \eta_X \circ e^{-1}\).
- **Shifts.** If \(C\) and \(D\) have shifts by \(\mathbb Z\) and \(F\) commutes with them,
  `unitIsoLocus_shift` shows that \(\eta_{X[n]}\) is invertible whenever \(\eta_X\) is. Mathlib's
  `Adjunction.rightAdjointCommShift` makes \(G\) commute with the shifts compatibly with the
  adjunction, and `Adjunction.unit_app_commShiftIso_hom_app` identifies the composite of
  \(\eta_{X[n]}\) and the commutation isomorphism \((GF)(X[n]) \cong (GF)(X)[n]\) with
  \(\eta_X[n]\).

For the remaining statements \(C\) and \(D\) are pretriangulated and \(F\) is a triangulated
functor.

- **Zero objects.** `unitIsoLocus_of_isZero`: the unit is invertible at a zero object \(X\),
  since \(G\) is additive (`Adjunction.right_adjoint_additive`), so \(G(F X)\) is zero as well.
- **Extensions.** `unitIsoLocus_ext₂`: for a distinguished triangle
  \(X_1 \to X_2 \to X_3 \to X_1[1]\), the unit is invertible at \(X_2\) whenever it is invertible
  at \(X_1\) and \(X_3\). The right adjoint \(G\) is triangulated
  (`Adjunction.isTriangulated_rightAdjoint`), the components of the unit form a morphism from
  the triangle to its image under \(G \circ F\) (`F ⋙ G` in Lean), which is distinguished, and
  Mathlib's `Pretriangulated.isIso₂_of_isIso₁₃` gives the claim.
- Together, these make `unitIsoLocus adj` a triangulated subcategory: an instance of
  `ObjectProperty.IsTriangulated`.

Consequently the unit is invertible at every object built, by zero objects, isomorphisms,
shifts and extensions, from objects at which it is invertible; induction principles over
bounded complexes take their hypotheses in this form.
