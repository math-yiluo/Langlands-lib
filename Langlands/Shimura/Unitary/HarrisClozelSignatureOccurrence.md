# Complex factors of the infinite summand

`realBaseSignatureProduct` identifies the infinite points of the division group
regrouped over the totally real subfield with the product of complex groups
in the signature charts. `realBaseSignatureInclusion` includes one such factor.

Given `W` of type `RealBaseFactorization` for a stable division summand,
`W.occurs_infinite` takes a nonzero bounded intertwiner into that summand along
a homomorphism to the infinite group over the CM field. It gives a nonzero
bounded intertwiner into `W.σ` along the regrouped homomorphism.

`W.exists_signatureFactor` assumes infinite transfer from the specified cuspidal
Hilbert realization, conjugate self-duality and the regular infinitesimal and
unitary central character data. For every real embedding `τ` it gives a
`ComplexGroupRepresentation` with infinitesimal character of weight
`baseChangeWeight (clozelCoefficientWeight Φ wt τ)` occurring by a nonzero
bounded intertwiner into `W.σ` along the signature inclusion at `τ`.

## Origin and proof

The inclusion `W.occurrence` gives an isometric embedding into the stable summand.
`HasBoundedOccurrence.inside` applies to its regrouped irreducible action because
the finite and infinite subgroups commute and their product is the adelic group.
The compatibility of regrouping with the infinite inclusion is
`divisionRealBaseAdelicEquiv_ofInfinite`.

Apply `IsInfiniteTransfer.exists_complexFactors` at the orientation of `Φ τ`.
`complexCoefficientAt_embedding` identifies the weight and
`divisionInfiniteInclusion_signature` computes the group homomorphism up to an
inner automorphism. After restriction to `W.σ`, translating the intertwiner by
the inverse conjugating element removes that automorphism via
`HasBoundedOccurrence.conjugate`.
