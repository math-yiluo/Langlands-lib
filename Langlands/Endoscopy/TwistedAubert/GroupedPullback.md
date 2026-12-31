# Controlling the normalized operator on a coarse flag space

This gives a sufficient condition for the kernel hypothesis used in the
coarse cutoff argument for AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §4.3, pp. 84–86.

Use the canonical topology of the $p$-adic field and a continuous field
involution. For an ordered refinement of $M$, `groupedBlocks` takes the
normalized products of the original column factors in each coarse block.
These are the `rowInductions` of their external tensors. Induction in
stages identifies the given representation with induction of these
products, which we then put at parameter zero. The tensor induction-in-stages kernel formula
identifies vanishing of the outer value at one with vanishing of the
original section on the parabolic of $M$. The final zero twist has the
identity as its underlying linear map on each factor.

`GroupedPairing` asks for equivalences between the pinned pullbacks of
the row products and the products in the opposite rows. When the shape
is symmetric, `grouped_equiv` applies the pinned pullback of induced sections
and the zero-parameter comparison of the resulting coefficients. At one,
both changes preserve vanishing. Transport through the two identifications gives an
equivalence from the twisted representation to the original one preserving
the kernel of restriction to the coarse parabolic.

In `kernel_of_grouped`, assume positive rank and that the given twist
is the pinned one. Composing this equivalence with the given operator
produces an ordinary endomorphism. Scalar rigidity for the original ordered
cuspidal induction makes the composition scalar. Thus if a section vanishes
on the coarse parabolic, the composition also vanishes there. The kernel
equivalence then gives vanishing of the transformed section at the identity.
The argument uses the specified operator and assumes the row equivalences.
