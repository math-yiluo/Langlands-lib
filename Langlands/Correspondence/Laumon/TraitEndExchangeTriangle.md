# The exchange of vanishing-cycles triangles along an automorphism of the end trait

Let `g` be an endomorphism of a chart `f : X → Spec(endRing k)` over `Spec ν`,
and let `νs`, `νK`, `νΩ`, `τ` be compatible extensions of `ν`. Let
`h : StrictTraitGenericPointsWeaklyEtaleStatement` be the hypothesis that the
generic points of the strict target trait are weakly étale (the Library proves
it as `strictTraitGenericPointsWeaklyEtale`); it provides the functorial cone of
specialization `chartSpecializationCone Λ f h`. Assume that `g × Spec νs` on the
strict chart (`traitEndStrictChart`) and the induced endomorphism of the
geometric generic fibre (`traitEndGeometricGeneric`) are isomorphisms. Under
these hypotheses `exists_isTraitEndExchange` constructs, for every complex `B`
on `X`, an exchange `TraitEndExchange` of the chosen vanishing-cycles triangles
that satisfies `IsTraitEndExchange` of
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`. Its first two
components are the canonical composites:

- the special-fibre pullback comparison (`pullbackSquareComparison` for the
  square `commSq_i` of `traitEndModelHom`), followed by the derived
  special-fibre pullback `L i^*` of `(traitEndInputIso).hom`;
- the nearby-cycles pullback exchange along `traitEndModelHom`, followed by
  the nearby-cycles map `Ψ` of `(traitEndInputIso).hom`.

Its third component is invertible. The theorem also records that this third
component is the transport to the chosen triangles, through
`chartSpecializationCone Λ f h`, of the third component of
`chartModelConeTriangleHom`.

## Proof

`traitEndModelHom_eq_chartModelHom` notes that `traitEndModelHom` is, by
definition, the endomorphism `chartModelHom` of
`Langlands.Correspondence.Laumon.ChartModelConeExchange` built from its
components. The theorem applies `exists_chartModelVanishingTriangleHom` to the
endomorphisms `traitEndStrictChart`, `traitEndSpecial`,
`traitEndGeometricGeneric` and to the isomorphism `traitEndInputIso`. The
remaining steps only change the form of the result:

- The first two components are converted to the form of `IsTraitEndExchange`
  by a kernel-checked definitional conversion. The local tactic
  `exact_opaque_comparison` treats `pullbackSquareComparison` and
  `NearbyCyclesModel.Hom.pullbackExchange` as opaque during this conversion
  (`Langlands.Tactic.castWithOpaque`).
- The existential is packed with an explicit motive (local tactic
  `pack_exists`).
- `exact_mod_proofs` closes the goal up to the proof terms that the Library
  definitions carry.

The statement is a theorem and not a definition of the exchange, so the
construction lives in an existential.
