# Reduction of `ArthurRowStatement` to its two inputs

The theorem `arthurRowReduction` proves `ArthurRowReductionStatement` (module
`Langlands.Endoscopy.CoTempered.ArthurRowInputs`): `ConjugateSelfDualTwistStatement` and
`TwistStableNormalizationStatement` imply `ArthurRowStatement` (module
`Langlands.Endoscopy.CoTempered.MixedRows`). This follows Arthur's construction of `π_ψ`
with its normalized twisted extension (AGIKMS §1.4; Arthur, *The endoscopic classification
of representations*, §2.2): `π_ψ` is the representation with L-parameter `φ_ψ`, and the two
inputs give its stability under the pinned twist and the normalized operator.

## The direct sum parameter

`ArthurRowReduction.exists_sumParameter` produces an L-parameter `φ` of the Weil group of
`E` (as the Weil group of the `p`-adic field `E.asPadicField`) of degree `N = ∑ j, d j`
whose trace at every `(w, b)` is the sum of the traces of the
`associatedArtinRep (Y j)` at `(standaloneWeilEquiv F E w, b)`, as required by
`MixedOperators.HasParameter`. Each `associatedArtinRep (Y j)` is pulled back to the Weil
group of `E.asPadicField` along `standaloneWeilEquiv F E` with
`MixedOperators.changeWeil`, and `Parameter.directSumL` assembles the pullbacks into a
block-diagonal L-parameter `φ`, reindexed along an identification
`(Σ j, Fin (d j)) ≃ Fin N`. The trace of the reindexed block-diagonal matrix is the sum of
the traces of the blocks (`Matrix.trace_blockDiagonal'` and reindexing of the trace sum by
`Equiv.sum_comp`).

## The representation

`ArthurRowReduction.exists_rep` takes a representative `A` of the automorphic class
`GLNormalization.onLClasses (artinMap c) ⟨N, pos⟩ (lClassOf φ)`
(`Correspondence.automorphicClass_has_representative`) and uses its underlying smooth
representation `A.obj` as `rep`. With the canonical topology of `E.asPadicField`, which is
the topology `(fieldData F E).topology`, `A.obj` is a representation in
`MixedSign.Space F E N`. It is irreducible because `A` is an irreducible admissible
representation, and `MixedOperators.HasParameter c Y rep pos` holds with the witnesses `φ`
and `A`, the equivalence `A.obj ≃ rep` being the identity.

## Assembly

Given the two inputs and the hypotheses of `ArthurRowStatement`, `arthurRowReduction`
takes `rep` from `exists_rep`. `ConjugateSelfDualTwistStatement`, applied with the same
hypotheses and `HasParameter c Y rep pos`, gives an operator `S` on `rep` with
`S (g · v) = glTwist σ N hσ g · S v`. `TwistStableNormalizationStatement`, applied to the
irreducible `θ`-stable `rep` with the `σ`-invariant character `ψW` and `N > 0`, gives the
operator `action` intertwining the pinned twist and `MixedOperators.ArthurNormalized σ hσ
ψW rep action`. An irreducible representation has finite length
(`SmoothRep.hasFiniteLength_of_isIrreducible`). These are the fields of the
`MixedOperators.ArthurRow σ hσ ψW c Y` whose existence `ArthurRowStatement` asserts.
