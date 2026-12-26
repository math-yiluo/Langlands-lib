# The integral adjoint model of each twist

The integral adjoint model supplies the ambient torus and its compact
subgroup used in Waldspurger, *A propos du lemme fondamental pondéré
tordu*, §5.4, p. 155. The setting here is the unramified diagram.
Different twists of one Levi may use different ambient semisimple groups.

`PinnedPosition` says that the maximal torus of the integral cover
model maps into the covering Levi through its given pinned torus, using
the specified comparison of covering Levis. `PinnedModels` records a
pinned adjoint face, the integral model and commutative square of
`CommonCellAction`, and a finite unramified stage splitting its integral
pinned torus.

`exists_pinnedModels` assumes `PinnedLeviExtensionStatement` and
`PinnedPosition`. The original smaller Levi is a cocharacter
centralizer. Its inverse image in the simply connected cover is again
a cocharacter centralizer by `CoverPreimage.exists_preimage_cocharacter`.
Precomposing its inclusion by the comparison isomorphism preserves this
property. The chamber of the common pinned Levi is rational, so the
extension statement applies to this particular inclusion. The resulting
central isogeny to an adjoint group specifies the generic projection
in `CoverLieMotion.exists_common`. The torus square now identifies the
image of the integral maximal torus with the pinned torus up to isogeny,
by restriction of that generic projection. `LiePinnedModel.of_isogeny`
constructs the integral pinned torus and `exists_stage` supplies the
splitting stage.

This construction stops at the integral model and splitting stage.
It assumes the extension of the rational chamber. It makes no
ramification assumption and gives no vanishing conclusion.
