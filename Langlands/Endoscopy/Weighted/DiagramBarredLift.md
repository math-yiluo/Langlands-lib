# Induced barred roots on the elliptic face

`DiagramLieData.BarredLift` expresses the lift and the torus coordinates
of the induced barred group before restriction to the elliptic face.
This construction uses `EllipticRootFamily` and the real directions of
`DiagramEllipticDirections` for the ramification argument in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.4, p. 155.

The inputs compare the lifted parameter and its restriction on the
covering torus, identify the coroots of the barred group with those of
the induced group at the projected lift, and relate the actual star action
to the finite one. The ambient coroot condition concerns the full cover.
For an elliptic face the results assume that the initial ambient root
embedding is surjective.

`projected_lift` computes the barred class of the projected central
element, and `evaluation` computes its product with the barred parameter.
For a vector of the selected Levi space, `direction` restricts the real
direction to the barred torus. The direction lies in the fixed centre of
the induced group by `direction_mem_induced`. Evaluating the equations
for this centre on a difference of conjugate cocharacters gives `fixed`.
Evaluating them on barred coroots gives `central`.

`in_levi` first identifies each coroot of the elliptic covering Levi with
an ambient coroot using `small_coroot`. Its value on every direction of
the selected space vanishes by `direction_zero`. The description of a
relative Levi by the roots vanishing on its space now puts the coroot in
the selected Levi. For a coroot neutral on the parameter, `evaluation` and
`BarredRow.inducedRoots` place its image among the induced coroots. Inverting
the barred torus identification and applying injectivity of the coroot map
then gives `matches_of_neutral`, with both the coroot and root equations of
`MatchesRoot`.
