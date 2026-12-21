# Marked classes via the neutral norm and difference maps

Fix a marked normalized component of the split cameral cover over a
geometric parameter. The action on the restricted torus combines inverse
deck pullback with the stabilizer action on the cocharacter lattice.
`SplitComponent.neutralNorm` constructs the two smooth quotient maps of
`NeutralNorm` for this action when the restriction of units is smooth
affine with geometrically connected fibers and the stabilizer order is
invertible in the field of the parameter. The order maps to a unit in
the global functions of the parameter curve. `GroupPowers` transfers the
geometric properties to the restricted torus.

`SplitComponent.exists_of_neutralNorm` uses a presentation of this kind
and a homomorphism from a geometrically connected centralizer to the full
fixed group. It assumes the chart formula for this homomorphism, the
regular splitting and deck identities, connected fibers of the fixed
group and norm kernel over the regular open, reduction atlases for the
norm and differences, and bijectivity on Picard components for the map
into the neutral fixed group. It gives an additive equivalence from the
centralizer Picard components to cocharacter coinvariants that computes
the marked classes. The bijectivity hypothesis is phrased for any proof
of affineness of the neutral fixed group so the component map is defined.

The mark supplies a point of the regular open by the cameral pullback
square. Over the smooth proper connected curve, `NeutralInclusion.affine`
then gives affineness of both neutral groups. Factoring the homomorphism
through the neutral fixed group preserves its chart formula by composition.
The two quotient maps, kernel inclusion and relation identity now supply
the inputs of `SplitComponent.exists_of_fixedNorm`.

This is a conditional step in the coinvariant calculation of Ngô,
*Fibration de Hitchin et endoscopie*, Lemma 6.6, as used in *Le lemme
fondamental pour les algèbres de Lie*, Proposition 4.10.3. Invertibility
of the stabilizer order is a sufficient condition for the construction
here. No deduction of that condition from the Weyl group order is made.
