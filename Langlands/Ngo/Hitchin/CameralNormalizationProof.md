# Equivariant simultaneous normalizations of the cameral family

`Langlands.Ngo.Hitchin.cameralNormalizationRepresentability` proves
`CameralNormalizationStatement`. This is the form of the representability
assertion of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.2,
Proposition 5.2.1, for the invariant cover and finite type parameter scheme
specified in `CameralNormalization`.

The proof supplies `Langlands.AlgebraicGeometry.relativeEquivariantNormalization`
to `cameralNormalization_of_relativeEquivariantNormalization`. The reduction
in `CameralNormalizationReduction` verifies the cover condition and identifies
the moduli problem as follows.

Write $U$ for the generically regular open of the parameter scheme $A$ and
$c$ for the restricted parameter. By `genericallyRegular_regularParameter`,
every parameter in $U$ meets the regular locus on its curve fibre. The
corresponding open in each fibre is dense since the smooth geometrically
connected fibres are geometrically integral. The pullback of the toral map
along $c$ is finite, flat and surjective, and is étale over this open locus.
The curve over $U$ inherits projectivity, smoothness and geometrically
connected fibres of pure dimension one by base change. These facts give
`cameralCover_isGenericallyEtaleCurveCover` for $c$, the first conjunct.

The finite type scheme $A$ over $k$ is noetherian, so $U$ is noetherian
and quasi-compact. The pullback of the group scheme to the curve over $U$
is finite étale, and invariance of the toral map gives the induced
`cameralAction`. The relative theorem applied to this action and the cover
above gives a separated finite type morphism $p : N \to U$ bijective on
geometric points. `CameralNormalization` abbreviates the relative equivariant
normalization for exactly this action. Thus the universal family supplied
by the theorem has the required cartesian pullbacks and unique classifying
maps with their cartesian identifications. Finally, $U$ is locally of finite
type over $k$ as an open of $A$. Quasi-compactness and local finite type
pass to the composite $N \to U \to \operatorname{Spec} k$, giving the
remaining finite type assertion.
