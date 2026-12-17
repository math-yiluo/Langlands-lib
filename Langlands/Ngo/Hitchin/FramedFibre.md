# Coordinates on the geometric split cameral curve

`FramedFibre.coordinates` supplies a Cartesian description of the fibre of
`splitCameralFamily` over a field-valued parameter. Its two coordinates
are a map to the splitting cover of the base-changed curve and a map to
the twisted toral space. The map to the splitting cover is the pullback
of the twisted toral cover along the specialized parameter evaluated below
the frame. On the first coordinate the semidirect product acts by deck
translation. On the toral coordinate a Weyl element acts through its
section evaluated at the current frame.

The proof first verifies these formulas for the split cover constructed
directly at the specialized parameter. The Cartesian square is the pasting
of the two defining squares. The action formulas use `transform_snd` and
`SplitCameralPairProof.act_toral`. The proof transports the formulas
through `SplitCameralPairProof.change_parameter`, whose isomorphism with
the actual fibre respects both coordinates. Equivariance follows by testing
the equality on the two projections of the fibre product, using
`SplitCameralPairProof.equivariant` on the family projection.
