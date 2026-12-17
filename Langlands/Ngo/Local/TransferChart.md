# Endoscopic transfer in one frame

`MatchesTransfer.chart` is the comparison needed to apply split cameral
transfer in Ngô §3.11 after trivializing the common torsor. Given a transfer
matching evaluations and two realizations of the root subgroups, it identifies
the map of sections on any affine test with `transferRootPoints` in the
charts of `RootChart`.

`param_transfer` uses compatibility of the two base charts to identify the
ambient parameter with the composite through the endoscopic quotient. Thus
the identity on global functions defines `ambientTest` over the ambient
invariant ring. The ring maps of `joint_transfer` agree on pure tensors
because transferring a frame retains both its split Cartan lift and the
underlying test. The characterization by values in all frames then gives
`equiv_transfer` on fixed points. Finally, the evaluation formula for
`MatchesTransfer` applied after every test change identifies the two families.
Restricting to root points gives the claimed comparison.
