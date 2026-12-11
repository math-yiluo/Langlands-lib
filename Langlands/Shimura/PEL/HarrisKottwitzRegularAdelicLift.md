# Rational lifts of regular stable adelic classes

The local tensor product over the rational completion decomposes into
the product of the local tensor algebras at the places of the totally
real field above it. Conjugacy of the ambient units in the factors implies
conjugacy in the product and hence in the rational local algebra.

At almost every rational prime, the integral chart theorem gives a
unitary conjugator whose rational basis coordinates and inverse are
integral. Scalar extension to a place of the totally real field respects
the involution and the conjugacy relation. The rational basis vectors
have integral coordinates in the chosen totally real basis at almost
every finite place of that field. Expanding in the rational basis and
using preservation of the valuation rings under the completion maps
then gives integral coordinates for the conjugator and its inverse.

The stable local components have the same multipliers as the given rational
point. Their underlying units are conjugate at the real and finite
completions of the totally real field. The cofinite integral result gives
the unitary conjugacy required by
`exists_rationalRepresentative_of_localUnitaryClasses`. The resulting
rational point is conjugate to the prescribed real component and is
unitarily conjugate to the finite component at every completion. Its
underlying rational unit is conjugate to the original one, so its reduced
characteristic polynomial is again separable. Applying the cofinite
integral result to this new point allows the local conjugators to be glued
to a finite adelic conjugator.

The real conjugacy and the prescribed stable real relation give conjugacy
of the two rational points over \(\mathbb C\). Their transporter is the
pullback of the conjugation orbit map along the second rational section.
It is a closed subscheme of the finite type rational similitude group.
A point over any extension makes it nonempty, and a nonempty scheme
locally of finite type over \(\mathbb Q\) has a point over
\(\overline{\mathbb Q}\).

The proof obtains the scalar tower used in the local arguments by
factoring the central action of the totally real field through the CM
center. The degree formula keeps the induced extension quadratic.
The rational involution and the reduced characteristic polynomial
condition agree for the induced data.

`nonempty_regularAdelicLift` gives a rational lift for every ordinary
adelic class in a regular rational stable class of the division group.
`regularAdelicClassesMet` gives the real-elliptic specialization
`RegularAdelicClassesMetStatement` used in the regular covolume comparison
of Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), Lemma 4.1, p. 660.
