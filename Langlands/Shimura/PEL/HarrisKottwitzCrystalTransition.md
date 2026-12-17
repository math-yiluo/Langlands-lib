# Recognizing a crystalline transition as a twisted conjugator

`VirtualDatum.transitionConjugator` takes a linear automorphism of the regular
module over a period field $J$, commuting with the rational left action and
intertwining two virtual Frobenius operators. It assumes that the Hodge form on
the new coordinates and the original Hodge form agree up to specified nonzero
scales after a common embedding into a field $\Omega$. It gives a similitude
$g$ over $J$ acting by that automorphism on the right, with
$g^{-1}\delta\sigma(g)=\delta'$.

The construction is the algebraic comparison needed when the scales of two
crystalline frames are in a Witt fraction field. `VirtualForms.exists_right_unit`
writes the automorphism as right multiplication by a unit. A nonzero pair for
the Hodge form exists by nondegeneracy. Dividing the transformed value at this
pair by the original value gives a scalar in $J$ whose image is the required
ratio in $\Omega$. The adjoint identity for the Hodge form and nondegeneracy
then give the similitude equation. Evaluating the Frobenius compatibility at
$1$ gives $\delta^{-1}g=\sigma(g)(\delta')^{-1}$ on the underlying units, which
determine the group elements since the scalar inclusion is injective.
