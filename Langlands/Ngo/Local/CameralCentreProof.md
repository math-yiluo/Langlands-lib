# Comparing tame classes on the cameral cover

`Langlands.Ngo.Local.cameralCentre` proves `CameralCentreStatement`.
The proof first compares the two cyclic calculations used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.9, pp. 52–53,
and then applies the comparison to the given cameral algebra.

Suppose equality of the Galois actions of two inertia elements on
the splitting field implies equality of their Weyl images. A lift of
a tame generator then generates the Weyl image and its Weyl action
raised to the field degree is trivial. This is `weyl_generator`.

To change generators, `torsion_change` tests a proposed torsion
identification on constant points of the inertia-fixed torus, using
`centreEquivariance`. For the first generator the tame quotient of
each such point has the required class by `tameFixed_class`. Lift the
class to the cocharacter lattice and transfer the resulting relation
by `tameRepresents_change`. This gives the same class for the second
generator. Uniqueness at one generator implies simultaneous uniqueness.

`cameralCentre_of_formula` starts with any surjective map satisfying the tame
formula. To show uniqueness, lift the image of each point to a
cocharacter and apply the formula at a single generator to both maps.
Take the torsion identification supplied by `weilCentreComparison`.
For an integral section lift its predicted torsion class to a
cocharacter. The branch comparison gives the tame relation, so the
section has that class. Injectivity of the identification detects
vanishing. The central value and kernel follow from the central
section assertions of the same comparison.

Finally `cameralSplitting` gives the field, generator and branch
equivariance. Equality of the Galois actions implies equality of the
translated generic evaluations, hence equality of Weyl images by
freeness. The generic evaluation agrees with the integral pullback
on \(C\) by `genericBranch_tmul` at \(1\otimes z\).
`cameralQuotient` supplies the surjection and its tame formula,
so the preceding comparison applies.
