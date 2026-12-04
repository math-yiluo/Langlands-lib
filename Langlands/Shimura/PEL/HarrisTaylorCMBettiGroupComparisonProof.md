# Proof of the Harris CM Betti–group cohomology comparison

`cmHarrisBettiGroupCohomology` proves `CMHarrisBettiGroupCohomologyStatement`: for supplied
`CMHarrisCompactComponents S` and every degree `i`, the complex scalar extension
`ℂ ⊗[K] cmHarrisBettiCohomology D C ρ U i` is `ℂ`-linearly isomorphic to the product over the
components `a` of `groupCohomology (cmHarrisComponentCoefficient …) i`.

## Coefficient sheaves under an intertwiner

`orbitSectionsMap` composes equivariant sections with an intertwining linear map, and
`orbitSheafIsoOfIntertwining` turns a linear equivalence `e : M ≃ₗ[R] M'` with
`ρ' g (e m) = e (ρ g m)` into an isomorphism `orbitSheaf p ρ hp ≅ orbitSheaf p ρ' hp` of the
coefficient sheaves of `LocallyConstantDescent` (`symm_intertwining` gives the relation for
`e.symm`).

## One component

`nonempty_cmHarrisComponent_baseChange` treats the component `a`, with `t = S.archimedean a`,
`g = S.finiteAdelic a`, lattice `Δ = cmHarrisComponentLattice D C U t g` and orbit projection
`p = cmHarrisOrbitProjection D C U t g` from the norm-one domain `X₁`.

1. `isQuotientCoveringMap_cmHarrisComponent` makes `p` a quotient covering map for `Δ`, and
   `cmHarrisComponentQuotient_compact_t2` makes the component compact Hausdorff. The projection
   is open (`isOpenMap_quotient_mk'_mul`), surjective, and two points with the same image differ
   by an element of `Δ` (`Quotient.eq''`, `MulAction.orbitRel_apply`).
2. `OrbitSheafBaseChange.nonempty_orbitSheaf_baseChange` with `L = ℂ` identifies
   `ℂ ⊗[K] Hⁱ` of `cmHarrisComponentRationalSheaf` (the coefficient sheaf of the rational
   representation `cmHarrisComponentRationalRep`) with `Hⁱ` over `ℂ` of the coefficient sheaf
   of its scalar extension `baseChangeRep`.
3. `cmHarrisComponentCoefficientConjugation` intertwines this scalar extension with the complex
   representation underlying `cmHarrisComponentCoefficient` (on pure tensors by
   `cmHarrisComponentCoefficientConjugation_tmul`, in general by induction on tensors), so
   `orbitSheafIsoOfIntertwining` identifies the two coefficient sheaves and their cohomology.
4. The norm-one domain is contractible (`S.contractible`), so
   `QuotientCovering.orbitSheafCohomologyIsoOfContractible` identifies the cohomology of the
   latter sheaf with the group cohomology of `cmHarrisComponentCoefficient`.

## Assembly

`cmHarrisBettiComponentCohomologyIso` writes the Betti cohomology over `K` as the product over
the finitely many components of the cohomology of `cmHarrisComponentRationalSheaf`.
`LinearEquiv.baseChange` transports this to `ℂ ⊗[K] –`, `TensorProduct.piRight` commutes the
tensor product with the finite product, and `LinearEquiv.piCongrRight` applies the
isomorphisms of the components.
