# Detecting the stable trace on geometric fibres

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 6.5.1, the component description of ordinary top cohomology leads to a fibrewise calculation. This module allows the component generator to vary over the base.

`HasFiberOrbitTrace` asks for a single trace morphism to the coefficient sheaf such that on each geometric fibre there is a [generating orbit with this trace](StableTop.md). The hypothesis does not require these generators to define a global section.

`factor_invariant_map` proves that an additive functor preserves the factorization of invariant maps through the invariant subobject when the group order acts invertibly on the ambient object. The norm is invariant and so factors through the given inclusion. Dividing this factorization by the group order gives a map in the opposite direction. After applying the functor, precompose this map with the invariant map under consideration. Composing back with the inclusion recovers the invariant map since every term in the norm gives the same composite.

`stableTopConstant_of_fibers` applies the result to geometric evaluation. The inclusion of the trivial-character piece stays split monic and invariant. The orbit and trace calculation on each fibre identifies the restriction of the trace to this piece as an isomorphism. Multiplication by the group order remains invertible since evaluation is additive. Both sheaves are constructible, the source by ordinary cohomology of the given constructible summand and the target by local freeness. [Geometric detection](../../Geometry/Perverse/GeometricDetectionProof.md) therefore makes the restricted trace an isomorphism of sheaves.

`PerverseAction.hasPointedAction_of_fibers` applies the result to degree $2d$ of each corrected trivial summand, supplying the locally free top used in the [proper model reduction](ProperStableSupport.md) for Theorem 7.8.3. It still requires the fibre presentation and global trace on the total top, equivariant reflection, lifts and the exterior action on the summands.
