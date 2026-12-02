# Inverse image after lifting module coefficients

The functor `liftedCoefficients` takes an `R`-module in universe `u` to its
underlying additive commutative group lifted to universe `u + 1`.
`liftModuleSheaf` applies it to the section modules of a sheaf on the small
étale site. The resulting presheaf is a sheaf because the underlying sets
undergo a pointwise universe lift. The Čech matching and gluing conditions
are preserved by the bijections between the two underlying sets at each object.

For `g : Z ⟶ X`, `liftInverseImageComparison` is the mate of the lifted
module inverse-image unit under the abelian inverse-image/direct-image
adjunction `Etale.upperStarLowerStarAdjunction`. Direct image is precomposition
by geometric base change and therefore commutes with the coefficient functor.
`liftInverseImageComparison_unit` records the resulting unit equality.

The comparison is an isomorphism by the universal property of the lifted
module unit. The Library's inverse image is formed by restriction to the affine
étale subsite, left Kan extension, and sheafification. Each comma category for
this Kan extension is essentially `u`-small. Forgetting the module action and
lifting the underlying abelian group preserve these colimits. Local injectivity
and local surjectivity are preserved by the sectionwise lift, so the coefficient
functor also preserves sheafification. The corresponding unit is the Kan
extension unit followed by the sheafification unit on affine étale objects.
Full faithfulness of restriction to those objects extends the resulting
hom-set bijection to the small étale site. The proof uses the covariant hom
functors to deduce that the mate is an isomorphism.

This comparison follows from the two constructions of inverse image in
`Langlands.Geometry.EtaleInverseImage` and
`WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs`. It allows degree-zero
continuity for the latter construction to be applied to the former with its
original coefficient universe.
