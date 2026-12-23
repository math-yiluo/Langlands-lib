# Stable flags and the full Levi

For a sign-compatible integral labeling of the even orthogonal form,
assume the two middle labels coincide. The split form is allowed over
both fields. For the definite middle pair assume conjugation on the
field is trivial in the flag subgroup and parameter criteria. These
calculations derive the component transport used for the orthogonal
induction conventions of AGIKMS (arXiv:2410.13504v3, §§1.2–1.3 and §1.7).

`stable_block` checks the specified reflection on the two middle axes.
It is block diagonal, so its adjoint action fixes the grading matrix.
`stable_parabolic` uses transport of the graded parabolic Lie algebra
to put the reflection in the ambient parabolic. `stableTransport` is
the resulting automorphism of the special induction data.

Left multiplication by a block diagonal matrix preserves any pattern of
zeros specified by pairs of labels, by the entry formula for a product.
The reflection squares to one, so preservation holds in both directions.
Applying this observation to both charts and using the special flag
criteria gives the following descriptions.

* `stable_induction` identifies upper isometries with the two chart
  images of the special induction subgroup.
* `stable_levi` identifies block diagonal isometries with the special
  Levi enlarged by the reflection.

Outside the split residual plane, `orthogonal_induction` puts the
reflection in the ambient induction subgroup as well. Since the
reflection is compact, it then fixes every split vector. This proves
`stable_split_of_regular` and `stable_parameter_of_regular`. The
identifications of the two full flag subgroups also cover the exceptional
plane and require no ambient induction subgroup equality.
