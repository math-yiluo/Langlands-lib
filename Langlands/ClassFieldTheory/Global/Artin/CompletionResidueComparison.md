# Reduction of global integers in a finite completion

Let `p` be a finite place of a number field `K` in any universe. The map
`globalIntegerMap p` embeds `𝓞 K` into the canonical valuation ring
`𝒪[FiniteCompletion K p]`. It composes the algebra map into the adic integers
with the inverse of `FiniteCompletion.canonicalIntegersEquiv p`. This last
step leaves the underlying field element unchanged, so `globalIntegerMap_coe`
identifies the composite into the field with the usual embedding of `K`
on global integers by definition.

The ring equivalence `completionResidueEquiv p` identifies `𝓞 K ⧸ p.asIdeal`
with `𝓀[FiniteCompletion K p]`. It uses `CompletionResidue.adicResidueEquiv`
to pass to the residue field of the adic integers, then the inverse of
`FiniteCompletion.canonicalResidueEquiv` to pass to the canonical residue field.

For every global integer `x`, `completionResidueEquiv_mk` sends its quotient
class to the reduction of `globalIntegerMap p x`. Apply the injective
`FiniteCompletion.canonicalResidueEquiv p` to both sides. The quotient formula
`CompletionResidue.adicResidueEquiv_mk` and the reduction formula
`FiniteCompletion.canonicalResidueEquiv_residue` then give the same reduction
of the image of `x` in the adic integers.
