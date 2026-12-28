# The Lie lattice stabilizer over a separable closure

`separableLatticeStabilizer` proves `SeparableLatticeStabilizerStatement`. Write $K=F^{\mathrm{sep}}$ and $O=\mathcal O_K$. Let $M$ be a model over $O$ whose integral group descends to a reductive group over $\mathcal O_F$. A generic point belongs to the image of the integral sections exactly when all rational character values are integral and its adjoint action preserves Lie lattice membership in both directions.

## Necessity

The valuation on $K$ takes values in the nonnegative reals. The character bound `IntegralModel.integralPoints_le_characterValuationKernel` gives valuation one for each character of an integral point. The adjoint action of an integral section preserves the lattice by `IntegralModel.adjoint_mem_lieLattice`. Applying this also to the inverse gives the reverse implication.

## Transport of the tests

`Preserves` expresses character integrality as membership in the range of the coefficient map. Together with the adjoint condition this makes sense over a general domain with fraction field. Both conditions pull back through a compatible isomorphism of models. Indeed, a character on the source can be precomposed with the inverse generic isomorphism. The generic Lie map intertwines adjoint actions and carries one lattice onto the other by functoriality in both directions.

The tests also descend along a coefficient extension that reflects integrality of field elements. For characters, extend each character on the smaller field and use functoriality of evaluation. For the adjoint test, `extend_adjoint` uses the compatibility of the Lie kernel base change equivalence with conjugation and the naturality of conjugation under the coefficient map. `IntegralModel.baseChangeMap_mem_lieLattice_iff` then reflects membership for both the vector and its translate.

## Sufficiency

Use the reductive group over $\mathcal O_F$ as the canonical model of its generic fibre and extend to $O$. The given integral group isomorphism induces a generic isomorphism by composing with the two generic fibre identifications. Transporting the tests along this isomorphism lets us work with the extended canonical model. In particular there is no descent assumption on the original generic identification.

By `Geometry.exists_finite_field_point_descent`, the generic point comes from some finite extension $L/F$ equipped with an embedding into $K$. The finite type hypothesis follows from smoothness of the reductive generic fibre. The lemma `tower_point` checks this equality for the generic comparison of successive base changes by computing the first projection of the pullback. The spectral valuation makes $L$ a local field and the embedding preserves the spectral valuation by `LocalField.spectralValuation_algHom`. Thus it reflects integrality and gives compatible maps between the three integer rings.

Apply the transport lemmas first to `IntegralModel.baseChangeTowerIso`, then to the extension from $L$ to $K$. The model over $\mathcal O_L$ is reductive by base change. For each character, the character and its negative have integral values whose product is one. Their normalized valuations are therefore one, giving zero height. The adjoint test now gives integrality by the local field criterion `RationalLie.mem_integralPoints_iff` in `LatticeStabilizerIntegral`. Extending the integral section to $O$ and applying the tower comparison and the initial model isomorphism gives the desired integral point.
