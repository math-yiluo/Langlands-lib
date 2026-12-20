# Picard components on the universal regular base and the anisotropic open

`hitchinPicardStrata` proves `HitchinPicardStrataStatement` by using one
family of pointed models both to describe the Picard component sheaves
and to identify the inverse image of the anisotropic open.
The result combines the pointed criterion of §5.4.7, the two component
sheaves of §5.5 and the opening assertion of §6.1 in Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
pp. 97–99 and 104. The geometric modification and dual image formulas
of Proposition 4.10.3 enter through `SplitPicardFormulas`. The hypotheses
also supply the rigidified representations on each pointed family.

## Comparing the two bases

`evaluation_changeRepresentation` rewrites the universal section on
\(X\) as `changedParameter` for the projection from the pulled back
scheme of sections. Its map to the original scheme of sections is the
counit of the pullback adjunction. The cartesian square of curves gives
properness of \(X\), and base change preserves finite type of the
parameter scheme and smoothness of the groups.

The restriction of the pulled back full group to the inverse image of
the regular open is a base change of the original restriction. The square
`CameralReducedProof.isPullback_restrict_pullbackSnd` therefore gives
geometric connectedness there. `RelativeIdentityComponent.smoothBaseChange`
identifies the pulled back inclusion as a relative identity component.
`neutralTorusChart` supplies a compatible chart for this subgroup,
so the hypothesis on single curves applies to both charts together.

## One family of pointed models

`markedPicardModels` gives one universal cameral normalization
for the whole geometric regular base. For each rational mark, choose a
radicial stratification of the pointed normalization. The surjective
étale scheme of frames has a lift of that mark over the algebraically
closed field by `LangWeil.SpaceFamily.exists_lift_of_surjective`.
The marked models for these choices use the specified torus charts and
have the geometric inertia and stabilizer labels. Choose this family
once, retaining the stratum and chart equalities and the monodromy proof.

`regularPicardSheaves` gives the full and neutral component
sheaves. The chart equalities give compatibility for every mark, so
`regularPicardExtension` supplies an extension morphism from
the neutral sheaf to the full sheaf. It is epic. On each pointed chart,
the restriction isomorphisms express the two sheaves as quotients of the
constant cocharacter lattice sheaf by `neutralRelations` and
`componentRelations` evaluated at the labels. Composing the neutral
projection with extension in these coordinates gives the full projection.
`pointedPicardSheaves` gives `DescribedBy` for both models,
including cocharacter interpolation. Together with the restriction
isomorphisms and projection equality this proves `OnPointedChart`.

## Descent of the open

Apply `regularNeutralComparison` to the original universal
section restricted to the generically regular base. The required
regularity is `genericallyRegular_regularParameter`. On each geometric
curve finiteness of the full Picard component group is equivalent to
finiteness for the neutral model. This provides the original-field
criterion required by `anisotropicDescent`.

For the geometric input to descent, use the monotone labels, frames
and two dual images of the very same marked models. The neutral group
is the specified pullback, so its comparison is the identity isomorphism.
Descent gives a cartesian integral surjection of regular bases and the
unique anisotropic open downstairs. At every mark the pullback selects
precisely the strata on which the stabilizer fixes no nonzero element of
the cocharacter lattice, with the induced order.
