# Proof of support on the fixed split directions

The theorem `heightSupport` proves `HeightSupportStatement` from the
module `HeightSupport`, for all universe levels of the fixed height space
and the index type of the proper family. The proof differentiates the
actual height lift `B.infiniteLift` at zero; no hypothesis beyond those of
the statement is used.

## Two general lemmas

Let $r$ be a smooth map from a real inner product space into a real Lie
group $N$, with $r(0)=1$.

`central_generator`: if the image of $r$ lies in the centre of $N$, then
conjugation by any $g$ fixes $r$. Differentiating this identity at zero
shows that every adjoint operator fixes the derivative $dr_0(x)$. Applying
`adjointEnveloping_ι_tmul` and then
`mem_center_of_adjointEnveloping_fixed` shows that
$\iota(1\otimes dr_0(x))$ is central in the complex universal enveloping
algebra.

`parts_empty`: let a unitary representation of a group $M$ containing $N$
act trivially on the image of $r$. The orbit map of every smooth vector is
then constant along $r$. Differentiating the composite shows that the Lie
derivative in each direction $dr_0(x)$ is zero.
`SmoothVectorManifold.envelopingAction_ι_tmul` identifies this Lie
derivative with the action of the generator. On a nonzero smooth vector of
a selected irreducible space the generator acts by the value of the
infinitesimal character $\nu$. Hence $\nu$ vanishes on every generator,
and when it does not, `selectedParts` is empty.

`zero_on_empty`: a continuous operator on the closed span of an empty
selection is zero.

## The height lift

Apply these lemmas to `B.infiniteLift`. It is smooth
(`Datum.contMDiff_infiniteLift`) and sends zero to the identity
(`Datum.lift_zero`). Its inclusion into the adelic group is `B.lift`,
since the finite component of `B.lift` is trivial (`Datum.finite_lift`).
Its image is central because the split subgroup lies in the centre
(`canonicalSubgroup_le_center`).

For each rational character $\chi$, composing with the logarithmic norm
gives the linear function $x\mapsto B.\mathrm{embed}(x)(\chi)$, by
`Datum.log_lift`. Differentiating at zero gives
`infiniteCharacterLogDifferential χ (tangent x) = B.embed x χ`. The left
inverse `Datum.project_embed` of the embedding then proves that the tangent
map is injective.

## Support of the selections

The geometric twist of the proper family preserves the split subgroup
(`map_mem_canonicalSubgroup`). With this, `Datum.action_lift` gives a
trivial action of the lift on the canonical space, and `inducedSlice` gives
a trivial action on each induced space of the proper family. If some
$\nu_j(z(x))$ is nonzero, `parts_empty` therefore makes the main selection
and every proper selection at $j$ empty. Each compression in
`piDisc` is then zero by `zero_on_empty`, its trace is zero, and the
coefficient vanishes at every height.

Finally, the two sums in `atRadius` are written with indicators on the
whole label type (`tsum_subtype`). At a label with
$\nu_j(z(x))\ne 0$ for some $x$ the summand of the larger sum is a zero
coefficient, and at every other label the two summands agree.
