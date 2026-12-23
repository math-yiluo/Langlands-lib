# A length criterion for a self-adjoint duality

This is an internal criterion for passing from an adjunction of smooth
representation functors to an equivalence. It applies to the composite of
the connected Aubert functor in AGIKMS, Appendix B, Theorem B.2.3(1),
with the smooth contragredient.

Let \(C\) be the full category of finite-length complex smooth
representations of a topological group. Suppose \(H:C^{\mathrm{op}}\to C\)
is faithful, preserves composition length, and has \(H^{\mathrm{rightOp}}\)
as a left adjoint. Then `finiteLengthDualUnitIso` identifies the identity
with \(H\circ H^{\mathrm{rightOp}}\) by the adjunction unit.
`finiteLengthAntiEquivalence` uses this identification and its opposite
to give an equivalence between \(C\) and \(C^{\mathrm{op}}\).

Indeed, faithfulness of the left adjoint makes each unit component a
monomorphism. The kernel of a morphism between finite-length objects is
again of finite length, so cancellation against the inclusion of the
kernel shows that a monomorphism in this full category is injective.
The unit has source and target of equal length. Additivity of module
length then gives length zero for the quotient by its image. Hence the
unit is bijective, and the component inverses are natural.

`repLength_contragredient` supplies the length calculation for the smooth
dual when compact open subgroups are cofinal and finite-length objects
are admissible. Induct on length, taking an irreducible quotient of a
nonzero object. Smooth duality reverses the resulting exact sequence by
`smoothContragredientShortExact` and the dual of the quotient is irreducible by
`isIrreducible_contragredient_iff`. Additivity of length and the induction
hypothesis for the kernel give the equality.
