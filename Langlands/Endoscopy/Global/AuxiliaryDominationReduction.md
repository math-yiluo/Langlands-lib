# Assembling the attached common extension

`AuxiliaryDualFibre.CommonRefinement` packages an auxiliary datum, its
attachment, a fibre comparison with the two original attachments, and
unramifiedness at each finite place where both inputs are unramified.
`AuxiliaryDualFibre.domination` reduces `Attached.DominationStatement`
to `AuxiliaryDualFibreStatement`, realization of a quasi-split z-extension
in global K-families, and three facts about quasi-splitness and
unramifiedness. It follows the fibre product
comparison of Arthur, *A stable trace formula I*, §6, pp. 82–83, with
the kernel character convention of §4, p. 58.

The family input is `Realization.AuxiliaryFamily.ExistenceStatement`
from `Langlands.Endoscopy.Global.AuxiliaryFamily`. For a quasi-split
z-extension over the given realization it supplies global families,
the central extension between them, a designated component and an
identification of its image with the realization. The associated
z-extension must equal the given one. The family satisfies the four
geometric clauses of `IsUnramifiedAt` wherever the source and kernel
are unramified.

## Installing the lift

`realize` first substitutes the equality of z-extensions. The lemma
`Refines.parameter` supplies a continuous parameter \(c\) on the
dual of the new kernel by pullback from the first kernel. Applying
the pairing to \(c\) supplies the character. Automorphy follows from
the correspondence in the normalization hypothesis since the kernel
is an induced torus. The factorization of the projected embedding
through \(c\) proves attachment with the given projection.

The theorem `auxiliaryDualModels` gives a family of global models whose
value at the chosen component is the one in the lift. Substitution
of that equality preserves all the dual embedding and projection data.
For each local model the proof rewrites the closure map by the equality
between the family and the setting. The lift, global family and
character now define one quasi-split auxiliary datum. The lemma
`Refines.comparison` yields the comparison on attached data. Its
construction uses neither a finite set of places nor local choices of
inertia lifts.

## All common unramified places

`ZExtensionQuasiSplitStatement` says that quasi-splitness ascends
along a z-extension. `ZExtensionUnramifiedStatement` equates
unramifiedness of its source with unramifiedness of the base and
kernel. `InducedTorusProductUnramifiedStatement` says that the product
of two induced tori unramified at a place is unramified there.

`fibre_unramified` transports each source condition
from the localized component by `localIso`. The equivalence gives
unramifiedness of the common base and of each kernel. The product
condition gives the result for the fibre kernel, then the converse
direction of the equivalence gives it for the fibre group.

`exists_commonRefinement` chooses the geometric family and a common
dual model for the fibre, then applies `realize` with the first standard
lift. At any finite place where both original data are unramified,
the geometric calculation and the property of the family give the first
four conditions for the new datum. `Common.inertia` gives the last one.
Finally `domination` chooses this refinement before introducing the
exceptional set. Applying the pointwise condition outside the set
proves the simultaneous conclusion under the listed hypotheses.
