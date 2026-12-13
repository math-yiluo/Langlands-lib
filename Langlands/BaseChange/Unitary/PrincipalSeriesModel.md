# Realizing a principal series subrepresentation in the group universe

Labesse's passage from elementary to spherical traces (1990, Proposition 9, pp. 527–528) applies the separation results to representations in a trace sum. The carrier of such a representation can lie in an arbitrary universe. `IsPrincipalSeriesModel` expresses its equivalence with an irreducible smooth subrepresentation of an unramified principal series on a carrier in the universe of the group, as used in `BorelData.IsSphericalConstituent`.

Given an injective intertwiner from an irreducible representation, `exists_principalSeriesModel` takes the actual invariant range and transports irreducibility by `rangeEquivOfInjective`. Each model is a subquotient by `IsSubrepresentation.isSubquotient`. Composing the given equivalence with the inclusion recovers an embedding on the original carrier.

If the principal series has a one-dimensional level-fixed space, `IsPrincipalSeriesModel.isSphericalConstituent_iff` identifies the spherical condition with nontriviality of the original fixed space. The equivalence preserves fixed dimensions, and the embedding restricts to an injection into the fixed line. Thus a nontrivial fixed space has dimension one.
