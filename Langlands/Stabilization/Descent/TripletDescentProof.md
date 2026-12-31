# Proof of the three-sum comparison from the Levi coefficient proposition

`tripletDescent` proves `TripletDescentStatement` by combining the two
changes of summation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.5, printed pp. 709–710. The first change uses the
proposition of VI.6.2 via `tripletSum`. The second uses
`leviParameterSum`, including the comparison of parameter multiplicity
with the determinant of the twist.

To pass between the two applications, the proof first checks that the
second weight computed at a class representative is the product of the
outer weight and the primed coefficient computed at the corresponding
Levi parameter. The maps of matrix groups preserve all three relative
indices, by injectivity and the specified images. The two split lattice
isomorphisms extend to rational isomorphisms intertwining the operators
$1-\theta$. They carry kernels to kernels and induce conjugacies on the
quotients. Thus the two absolute determinants used in the primed
coefficient are preserved. Both ambient data are elliptic, so only the
elliptic branch of `iLevi` enters this comparison.

A topological group isomorphism preserves the identity component by
continuity in both directions. Pulling the subgroup back along the
isomorphism preserves its index. Applying this to the four topological
groups in the Levi coefficient, and using the two bijections of
localization kernels, proves invariance of `mwCoefficient` at the Levi.

The first change of summation gives a sum over the dependent pairs of
Levi indices and parameters. Each parameter set and each set of fixed
lifts is finite by `leviParameterSum`. The finite sum over pairs becomes
an iterated sum. The weight comparison puts its inner sum in the form
`primed`. Applying the second change at each outer index with the class
function pulled back along the parameter map gives `unprimed` and hence
the last equality.
