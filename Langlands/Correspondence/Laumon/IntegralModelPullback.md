# Pullback of integral, rational, and residue cohomology models

For a morphism of schemes `p : W ⟶ X`, `integralSchemeUpperStar` is the derived pullback
of bounded constructible complexes of condensed modules over `𝒪_E`, the integers of a
finite extension `E` of `ℚ_ℓ`.

`integralSchemeUpperStarRationalizationIso` identifies the pullback of the
rationalization of a complex `T`, along `𝒪_E → E → ℚ̄_ℓ`, with the rationalization of
its pullback. It composes the isomorphisms expressing that derived pullback commutes with
derived extension of scalars.

`integralSchemeUpperStarReductionIso` does the same for the first derived reduction to
the residue field, followed by the functor that views residue module objects as pro-étale
sheaves of modules. It uses the agreement of derived pullback with the levelwise pullback
for these coefficients and the compatibility of that functor with pullback.

`integralSchemeUpperStarEtaleReductionIso` starts from an identification of the reduction
of `T` with the pro-étale realization of a bounded below étale complex `B`. It identifies
the reduction of the pulled-back complex with the realization of the étale pullback of `B`,
since the étale-to-pro-étale comparison commutes with pullback.

`etaleModelUpperStarExtendScalarsIso` concerns a further ring map `ρ` from the residue
field to `Λ`. If derived extension of scalars along `ρ` sends `B` to an étale sheaf `G` in
degree zero, it sends the étale pullback of `B` to the pullback of `G` in degree zero. The
proof uses the commutation of étale pullback with derived scalar extension and the
exactness of étale pullback.
