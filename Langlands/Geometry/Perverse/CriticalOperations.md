# Critical support under pullback and twists

The critical support of a complex records the points where the perverse upper
stalk bound in degree $-1$ fails. The arguments here follow directly from the
stalk definition in `CriticalSupport`. At a fixed point it suffices to preserve
vanishing of all stalk cohomology groups that were zero, as expressed by
`criticalSupport_of_stalk` and its isomorphism case.

For an integral morphism, the dimension of a point closure agrees with the
dimension of the closure of its image by `dim_closure_integral`. Together with
`stalkZero_pull_iff` this bounds the critical support of the pullback by the
inverse image of the original critical support (`criticalSupport_integral`).

For a tensor factor trivialized by a finite étale surjection we lift each point
to the cover. There `pullTrivialTensor` identifies the tensor product with the
pullback of the original object. Stalk vanishing descends at this point, giving
`zero_stalk_tensor_trivial` and `criticalSupport_tensor`.

Finally `criticalSupport_openTwist` treats restriction to a quasi-compact open,
such a twist there, and extension by zero. On the open the unit isomorphism
of `extendPull` reduces the assertion to the tensor result. Outside it,
`zero_extend_outside` pulls back to the closed complement, where disjointness
makes the entire extension vanish.
