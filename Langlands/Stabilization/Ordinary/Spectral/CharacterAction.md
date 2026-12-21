# Multiplication of ordinary characters after central projection

Arthur's separation argument in *A stable trace formula III*, §4, pp. 44–46, uses powers of the scalar by which a multiplier acts at a given infinitesimal character. Here the input is the archimedean operator law `TestCompacts.ArchScalar` with scalar $c$, and the output is multiplication by $c^n$ on an ordinary character after central projection.

## Irreducible space

`UnitaryModel.onSpace` bundles the restriction of the ambient action to the model's pointed irreducible subspace. Its orbit maps are continuous by continuity into the ambient space and the subtype topology. `PreservesArch.integrated_normOneAction` applies the norm-one integral formula on this subspace. Thus the local hypothesis is imposed on the irreducible representation itself. Applying the trace ideal and trace linearity laws gives `character_normOneAction`, including traceability of the output when the input is traceable.

## Projection and powers

For a `CentralDatum` $A$, `normOneSection` is the same linear section of projection used in the definition of `Level.lift`. The endomorphism `projectedAction` of the range of $A.\mathrm{project}$ applies the norm-one operator to this section and projects back.

Fix a class with the specified central character on the norm-one part of the centre datum and a quotient measure compatible with the two integration measures. `integrated_congr` first uses `CentralFibre.project_eq_iff` to identify equality of projected functions with equality of their central integrals on the norm-one group. The height kernel is central there. Hence `CentralLift.action_eq_of_project_eq` gives equality of integrated operators. This removes the dependence on both input and output lifts from the integrated scalar law. The proof of `character_projectedAction_pow` takes a section at each intermediate projected test and inducts on the exponent. Traceability propagates at each step, and the character gains another factor of $c$.

`character_level_pow` applies this identity to two finite sets of places with their respective levels when the adelic extensions of the tests are related by the indicated power. Existence of such a level representative is a separate question. The construction here gives an endomorphism on the full projected range.
