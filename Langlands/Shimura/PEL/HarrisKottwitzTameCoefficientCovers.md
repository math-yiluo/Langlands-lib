# The tower of full tame Harris coefficient covers

`cmHarrisTameFullCoefficientGroups` forms the inverse system of quotients of the
base tame level by its full coefficient sublevels. A transition retains the
representative in the base level. `cmHarrisTameFullCoefficientGroupComparison`
compares this system with the full rational residual groups by insertion at the
hyperspecial factor. `cmHarrisTameLambdaResidualProjection` maps it to the
congruence quotients for the single coefficient place. Naturality of both maps
is checked on representatives.

`cmIntegralTraitFullCoefficientCovers` equips the represented covers of the
integral base model with their forgetting maps. Forgetting commutes with the
inverse deck translations because both orders have the same level arrow. The
result is an equivariant diagram for the tame residual group system.

`cmIntegralTraitFullCoefficientCoverProjection` collects the level inclusions
of `HarrisKottwitzTameLambdaStageCovers` into an equivariant morphism to the
single-place cover diagram restricted along the residual group projection.
Its naturality follows from composition of level inclusions on the represented
tower. These constructions use the integral models and finite étale level maps
in `HarrisKottwitzIntegralTraitTameTorsor`.
