# Loop characters of central representatives on a tame sheet

`tameSheetCentreProof` proves [TameSheetCentreStatement](TameSheetCentre.md).
Write $X$ for the character lattice and $Q$ for its root lattice. For the
specified regular lift, chart map $\kappa$, Weyl element $g$ and field
automorphism $\sigma$, `tameSheetCentre` produces a single family of integral
sections $s_\psi$ indexed by $\psi\colon X/Q\to k^\times$. Their reductions
meet every rational component. For every $\psi$ the loop character of
$s_\psi$ equals the underlying character of `tameCentre R g σ ψ`.

The proof uses `RegularTorusFrame.ofLift` with the given lift $l$. The
formal disc lies over the constant projection to $\operatorname{Spec} k$
by the pullback equation for the family and `FormalDisc.over`. Thus
[RegularTorusChart.sheetCentre](TameSheetCentre/Sheet.md) supplies the
family and its chart values in this frame.

To compare with the loop character, `Disc.loopPoint_section` expresses the
loop point of an integral section as its restriction to the puncture. The
hypothesis on $f$ identifies its further restriction with pullback along
$\operatorname{Spec} F\to\operatorname{Spec} k[[t]]$. The lemma
`UnitRestriction.chart_sheetCharacter` then identifies the character of
the image under $\kappa$ with evaluation in the given chart. Indeed,
`dualBasisHom_coord` computes each coordinate of `sheetCharacter`,
`IsChartMap` identifies it with the value on the corresponding dual basis
element, and `dualBasis_hom_ext` gives equality on all of $X$. Applying the
global sections isomorphism for $F$ gives exactly the chart values above.

This argument uses `HasDiscCentre` as a hypothesis. It concerns the central
representatives in [HasTameSheet](TameSheetLoop.md). The separate neutrality
test for arbitrary sections reducing to the identity component lies outside
this assertion.
