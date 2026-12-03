# Compact adelic quotients of the Harris division groups

Module `Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient`.

The unit group of the central division algebra over the CM field has
compact norm-one rational adelic quotient by
`divisionAlgebraUnitsCompactQuotient`. It is connected reductive by
`FiniteAlgebraUnits.isConnectedReductive`. The closed embedding of
norm-one quotients under Weil restriction carries this compactness to
the rational Weil-restricted group.

The group scheme of similitudes embeds as a closed subgroup of the
rational unit group by `AlgebraInvolution.SchemeModel.toAlgebraUnits`.
The identification `FiniteAlgebraUnits.weilRestrictionIso` supplies
the ambient Weil restriction. The subgroup of unitary elements is the
closed fibre of the multiplier over one, hence also embeds into this
ambient group. The closed immersion theorem for norm-one rational
quotients then proves `compactNormOneRationalQuotients` for both groups.

The complex splitting of the similitude group into general linear
factors and a multiplicative group proves its connected reductivity by
field-extension reflection. With the analogous result for the unitary
group, the homeomorphism from the norm-one quotient to the canonical
quotient by the positive split centre and principal points gives
`compactCanonicalRationalQuotients`. These compactness results address
the adelic quotient step in Clozel (1991, Lemma 5.7).

`compactScalarAndUnitaryQuotients` identifies these compact quotients
using the division split-centre calculation. The unitary split
component has no coordinates, so its adelic positive image is the
identity subgroup. Its canonical quotient is therefore the quotient
by principal unitary points. For the similitude group the actual
scalar torus is a split component, so the positive image of this
torus gives the canonical quotient by positive homotheties and
principal points.
