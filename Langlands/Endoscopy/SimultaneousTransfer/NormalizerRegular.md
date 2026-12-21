# Regularity under the rational twisted normalizer

For the normalizer action of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. I, I.3.1, pp. 56–57, the orbital
calculation uses points regular in both the Levi and the ambient group.
`SourceLevi.regular` proves that the action of the
[rational normalizer](RationalNormalizer.md) preserves this locus and the
Levi square root of the discriminant.

`SourceLevi.algebraic` lifts conjugation by the normalizing element to an
algebraic automorphism of the Levi. In detail, pull the closed immersion
of the Levi back along its conjugate. The first projection is a closed
immersion whose image contains the images of the rational points by
`groupMap_spec` for the inverse element. These points are Zariski dense
by smoothness, connectedness and affineness over the local field. The
Levi is reduced, so this surjective closed immersion is an isomorphism.
This gives containment of the subgroup functors and therefore a
factorization of the conjugated inclusion as a group morphism. Applying
the same construction to the inverse and cancelling the inclusion gives
the desired automorphism.

By `LeviCoordinates.leviSquare` and the ambient conjugation identity,
this automorphism intertwines the two twisted adjoint automorphisms on
the Levi. `RegularModel.transport` moves the preserved geometric Borel
pair and the full centralizer inclusion by the inverse intertwiner.
The centralizer model itself stays unchanged, retaining commutativity
and the torus condition on its neutral component. The same argument
with the ambient inner automorphism gives ambient regularity.
`sqrtDiscriminant_transport` applies the Lie equivalence of the
intertwiner to the moving determinant, as in
[stable covariance](StableCovariance.md).
