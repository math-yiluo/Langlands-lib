# Weyl lifts through the cocharacter quotient

The comparison of split centers for the diagram in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.7(1),
pp. 10–11 and II.4.4–8, pp. 303–309 uses the action on the quotient
torus. The following integral calculations are derived from the diagram
root rows and the wall reflections of `DiagramWallReflection`.

## Reflection on the quotient

Write $\pi$ for the cocharacter projection. The twist is based, so the
roots in a restriction fibre form one cycle by `sameCycle_iff`.
Consequently their coroots have a common projection (`project_coroot_eq`).
For an indivisible restricted root $r$, take the highest lifts, over $2r$
when $r$ is multipliable and over $r$ otherwise. Their reflections commute.
For their product $w$ and any highest lift $j$, `wall_project_formula` gives

$$
\pi(wy)=\pi(y)-\langle\chi_r,\pi(y)\rangle\,\pi(\alpha_j^\vee).
$$

Indeed `wall_coweight` subtracts the sum of the individual corrections.
Factor out the common projected coroot and use `highest_norms` and
`norm_pair` to evaluate the sum of the coefficients by the norm character
$\chi_r$. In particular the projected result depends only on $\pi(y)$.

The product negates the sum of the highest coroots, which also equals
the sum of the coroots over $r$. Both before and after applying $w$ the
latter summands have common projection. Cancelling the positive number of
summands in the torsion-free target gives `wall_project_coroot` for each
lift over $r$.

Suppose a target root $a$ pulls back to a positive integral multiple of
the orbit sum and its coroot is the specified multiple of a projected
coroot over $r$. Then $w$ fixes the projection whenever $a(\pi y)=0$,
and it negates the projection of the indicated lift $c$ of $a^\vee$.
Apply the first assertion to $2y-a(\pi y)c$ and cancel two to obtain
`wall_project`, the target reflection formula on every projected argument.

## From roots to the star action

`DiagramCoverTori.Rows.wallRoot` selects the indivisible restriction of the
ambient root in a first-cover row. The row's root and coroot identities
supply the factors for `wall_project`. Induction on products of reflections
now gives `lift_weyl`, an elementwise lift of the target Weyl action.
No simultaneous choice compatible with multiplication is asserted.

For `starLifts_of_galois`, write the target Galois action as the star
action corrected by a Weyl element, using `DiagramPinned.actualAction`.
Lift this Weyl element and undo the correction in the source. This gives
ambient star lifts whenever the ordinary Galois actions on the projection
have source lifts up to Weyl action.

`starLifts_of_torus` assumes a source pinning with a root datum equivalence,
a ground-field torus map inducing $\pi$ in those coordinates, and source
monodromy containing the source star operators there. Transport the source
Weyl correction across the equivalence by `extend_weyl`. Postcomposition
by the base-changed map commutes with the ordinary Galois action, giving
the hypothesis just used. The conclusion concerns the full root set.
Further restriction to a Levi requires additional compatibility.
