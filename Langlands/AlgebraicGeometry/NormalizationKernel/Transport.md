# Pullback of framed representatives

The comparison needed for `NormalizationKernelStatement` must be natural
in the parameter scheme. This module works with a commutative square of
schemes. The source opens may be smaller than the preimages of the target
opens, allowing the use of chosen affine charts.

`pull_frame` restricts the formula for the pulled-back rigidification on
the whole scheme to an open. `pull_rep` pulls back a local frame, using
the compatibility of pullback of sections with composition and the
commutativity of the square. The scalar unit describing the original
frame then pulls back by the map on functions.

For `pull_proj` a given quotient representative agrees locally with a
representative from a frame. The ratio comes from a downstairs unit, so
`NormalizationUnits.common_frame` adjusts the frame to use the given
representative. Pulling it back and using sheaf separatedness proves the
claim for a section. Finally `pull_displays` transports the two lifts
in `Displays` along the square. Compatibility with reduction transports
their residues, and `pull_proj` applies on the principal open defined by
the pulled-back product downstairs.
