# Geometric loop charts on the closed discs of a curve

Let `X` be smooth of relative dimension one over an algebraically closed
field `k`. Choose disc coordinates `δ` and a closed point `x`. Use the
geometric test algebra `k` itself. The coefficient ring at `x` is a field
by `atPointEquiv X k x x.property`. Transporting the field structure in
`closedDiscField` preserves the existing commutative ring structure. The same
isomorphism proves algebraic closedness.

Fix a parameter `a`, an invariant morphism `χ` from a space `V` with an action
of a group scheme `G`, a Higgs object `P` over `a`, a section `q` of its
bundle over the disc, and an open `O` in `V`. The section gives the reference
field. `ClosedDiscChart` is an `IntegralLoopChart` for this fixed datum over
the coefficient field. It requires a group isomorphism to loops identifying
the given subgroup with positive loops and the given coset test with
integrality of the inverse translate.

Assume `G` is smooth affine and `χ` is affine. Use a stabilizer evaluation
`E` for a commutative affine, flat, locally finitely presented group scheme
`J` over the invariant base. `Represents` says that a translation `t` in the
chart comes from evaluation at the reference field of a centralizer loop
whose coset has the specified local Picard class `p`.

* `marked` takes the passing cosets bijectively to the local Springer fibre
  by `springerEquiv`. For passing cosets `z` and `w` with `w = t • z` and
  `Represents E t p`, `marked_translate` identifies the resulting change with
  the action of `p` in `sectionAction`.
* Suppose further that `E` presents a gerbe on `O`, the inverse image of an
  open `rs` under `χ` lies in `O`, and the whole characteristic arc lies in
  `rs`. Then `unmarked` uses `DiscLoop.awayEquiv` to give a bijection to
  local Picard classes. `unmarked_unit` detects the coset of one among the
  passing cosets. Under the same translation hypotheses as above,
  `unmarked_translate` identifies the change with left multiplication by
  `p`. Both formulas follow from the corresponding regular-disc laws.
