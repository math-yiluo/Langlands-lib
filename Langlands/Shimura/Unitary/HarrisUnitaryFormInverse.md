# Invariant forms from relative cochains

The map `harrisFormCochain` sends an invariant form to an alternating map on the complexified
Lie algebra with values in \(C^\infty(\Delta\backslash G)\otimes W\). The space
`harrisInvariantForms` constrains a form only on the negative-line ball, and the cochain depends
only on that restriction. This module constructs, for an alternating map \(c\), the form
`harrisCochainForm c` on the ball, extended by zero outside it. When \(c\) vanishes on the
compact Lie algebra and is equivariant for the compact subgroup, this form is an invariant zero
extension and its cochain is \(c\). In the converse direction the cochain of an invariant form
determines the restriction of the form to the ball. So the cochain determines the whole form
when the form is a zero extension. With the module
`Langlands.Shimura.Unitary.HarrisUnitaryFormCochain` this gives a bijection between invariant
zero extensions and such cochains. It is the bijection of Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition,
VII.2.5 and VII.2.7, printed pp. 141–142, between invariant forms on the symmetric space and
relative cochains.

## The section and the inverse frame

`harrisBallSectionAt` is the explicit section of the orbit map: a group point over each point
\(z\) of the ball, the identity outside the ball. Any group point over \(g\cdot0\) differs from
it by an element of the compact subgroup (`harrisBallSectionAt_inv_mul_mem`). The frame at
\(g\) composed with the lift `harrisBallLift` is the derivative of the action of \(g\) at the
origin (`harrisBallFrame_harrisBallLift`). The derivative of the action of \(g^{-1}\) at
\(g\cdot z\) inverts it (`fderiv_harrisBallMap_inv_apply`). So
`harrisBallInverseFrame z`, the derivative at \(z\) of the action of the inverse of the
section, inverts the frame at the section composed with the lift
(`harrisBallFrame_harrisBallSectionAt_lift`, `harrisBallInverseFrame_frame`). It depends
smoothly on \(z\) (`contDiffOn_harrisBallInverseFrame`): it is the inverse of a smoothly
varying invertible map, and inversion of continuous linear maps is smooth. In particular every
tuple of tangent vectors at a point of the ball is a frame of model tangents at a group point
over it (`exists_harrisBallFrame_eq`).

## The form of a cochain

For an alternating map \(c\) on the complexified Lie algebra, `harrisCochainForm` is the form
\[z\mapsto\bigl(w\mapsto e\bigl(c(\operatorname{lift}(\text{inverse frame}(z)\,w))(s(z))\bigr)\bigr)\]
on the ball, extended by zero. Here \(c(x)(g)\) is the value at \(g\) of the induced function
of \(c(x)\) (`harrisInducedEval`). Its values are real alternating maps by restriction of
scalars (`alternatingRestrictScalars`) and are continuous by finite dimension
(`toContinuousAlternating`). The form is smooth on the ball (`contDiffOn_harrisCochainForm`).
The induced functions are smooth along smooth families of group points
(`contDiffOn_comp_of_mem_harrisUnitarySmoothInduced`, based on
`contDiffOn_comp_of_contDiffAt_exp`), and the section and the inverse frame are smooth.

Assume that \(c\) vanishes when one argument lies in the compact Lie algebra and is
equivariant for the compact subgroup. Then on the frame at any group point \(g\) the form
recovers \(e(c(y)(g))\) (`harrisCochainForm_frame`). Two lifts of the same tangent differ by an
element of the compact Lie algebra (`harrisBallLift_frame_sub_mem`), and such differences do
not change the value (`alternating_eq_of_sub_mem`). Also \(g\) and the section at \(g\cdot0\)
differ by an element \(k\) of the compact subgroup, which is absorbed by the equivariance of
\(c\) and `harrisBallFrame_mul_compact`. Consequently:

- the form is a smooth invariant form (`harrisCochainForm_mem`,
  `harrisCochainForm_mem_smoothSections`), with invariance from the left equivariance of the
  induced functions and `harrisBallFrame_mul`;
- its cochain is \(c\) (`harrisFormCochain_harrisCochainForm`), by comparison on real tuples;
- an invariant form whose cochain vanishes vanishes on the ball
  (`apply_eq_zero_of_harrisFormCochain_eq_zero`), because every tangent tuple is a frame.

The helper lemmas `multilinear_eq_sum_basis` and `continuous_multilinear` expand a real
multilinear map in a basis and deduce its continuity on a finite-dimensional space. The retained
source is `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
