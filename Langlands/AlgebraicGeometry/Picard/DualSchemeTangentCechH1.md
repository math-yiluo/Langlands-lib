# The chosen dual's tangent map on a specified affine cover

The tangent space at the origin of the chosen dual of an abelian scheme over a
field identifies with the first structure-sheaf cohomology of the original
abelian scheme. The comparison here accepts an ordered finite affine cover and
computes the class using the actual Poincaré family.

`dualTangentDeformationLinearEquiv` uses the additive and scalar identities of
`dualTangentDeformationEquiv` from `DualSchemeTangentH1`. Its forward map sends a
tangent vector to the line-bundle deformation class of the Poincaré family
pulled back along the associated dual-number point, with the factors rearranged
by `relativeSpaceSymmetry`. This pullback is `dualTangentPoincareBundle`.

`dualSchemeTangentH1Equiv` composes that equivalence with
`deformationH1LinearEquiv` on the supplied cover. An isomorphism between the
pulled-back bundle and the bundle glued from a normalized additive cocycle gives
equality of their ordinary deformation classes. The cohomology comparison
therefore sends the tangent vector to `allPairsH1Map` of that cocycle, by
`deformationH1LinearEquiv_cocycleDeformationClass`.

For frames normalized by a trivialization on the zero section,
`dualSchemeTangentH1Equiv_of_normalized_frames` uses the same formula with the
coefficients of their actual transition units. The normalized-frame
reconstruction in `DualNumberDeformationPresentation` gives units of the form
`1 + εaᵢⱼ` and identifies the glued bundle with the pullback. The resulting
representative of the tangent class is the additive cocycle `aᵢⱼ`.
