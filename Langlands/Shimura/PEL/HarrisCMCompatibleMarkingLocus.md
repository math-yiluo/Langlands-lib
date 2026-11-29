# The compatible marking locus

Fix Harris arithmetic and signature data, the tensor and Picard
prerequisites, and an ordinary polarized datum of the Harris dimension
with an ordered full marking over a locally noetherian `S` over `Spec F`.
Supply a separated locally finite type scheme over `S` with a natural
representation of actual relative endomorphisms on locally noetherian
tests. The closed Harris action scheme classifies the integral order
actions satisfying the full Rosati and normalized Lie determinant
equations. With the Weil-transition and rational
profinite-integer/adele comparisons, `GeometricMarkingCompatible` tests
the pulled-back marking against the classified action at a geometric
point.

`compatibleMarkingLocus` takes the union of the connected components
where the universal action and the pulled-back marking are compatible at
every geometric point. Every component of the locally noetherian action
scheme is open, so the locus and its complement are open. `clopenChart`
is the actual open subscheme.

The membership, factorization and representing comparisons also take
duality base-change naturality, finite étale abelian torsion, and a
compact open adelic level whose subgroup is exactly the Harris integral
principal congruence subgroup at the marking modulus. Each geometric
point factors through its component. The pullback comparison reflects
the pointwise condition, and point independence for this principal level
gives compatibility throughout the component.

On a locally noetherian test, a map to the joint action scheme factors
through this open subscheme exactly when the marking is compatible at
every geometric point. Algebraic closures of residue fields detect
the whole image of the map. The open immersion gives unique
factorization. `compatibleMarkingLocusIso` then gives the natural
comparison with the marked action subfunctor. Its naturality is
restriction of the actual order action.
