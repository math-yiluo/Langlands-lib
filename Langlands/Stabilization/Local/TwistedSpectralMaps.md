# Ordinary Levi maps from spectral coefficients

Mœglin–Waldspurger, vol. 2, VIII.1.5(1), pp. 945–946, uses the
ordinary weighted character map in the definition of compact theta.
The proof on p. 946 uses its conjugation law. The ordinary map also
enters the invariant integral of vol. 1, II.1.6, pp. 197–198, and
the compact link of vol. 2, VIII.1.9(1)–(3), pp. 954–955.
`TwistedSpectralMapsStatement` constructs the family `OrdinaryMaps`
of [TwistedInvariant](TwistedInvariant.md) from spectral models
and a conjugation identity on their coefficients.

For each strict incidence \(l<g\), `CharacterTower` gives a twisted
Levi inclusion and a `LeviSpectrum`. The given height projection must
be the affine projection of this inclusion, including the image of the
Levi origin. `CharacterInputs` assumes regularity, finiteness at fixed
level, the Paley–Wiener property, descent series and equivariance under
imaginary central twists for every continuous dual projection in the
recentered charts. The indexed traces must come from the specified
unitary representations. A common family at \(l\) maps onto each set
of indices for \(l<g\), with equality of the compact trace functionals.
Neither injectivity nor common choices of lattice coordinates are
required.

The ordinary maps act from compact tests with the ambient Haar line
to almost compact orbital classes with the Levi Haar line. The trace
uses the fixed source measure. The weighted coefficient \(J_l^g(i,y,f)\)
uses the negative phase at the coordinate of height \(y\) and probability
Haar measure on the imaginary torus, as in
[SpectralPhi](Weighted/SpectralPhi.md). Write \(T_{i,y}\) for the
compact trace of the slice at \(y\). `Conjugates` assumes that the
conjugation differences \(\delta_{g,a}f\) have zero orbital class and
that for \(l<g\)
\[
 J_l^g(i,y,\delta_{g,a}f)
 = T_{i,y}([q_{g,a,l}f])+\sum_{l<k<g}J_l^k(i,y,q_{g,a,k}f).
\]
Here the diagonal class is included into the almost compact quotient.
In the interpretation on p. 946 the ambient term has been subtracted
and \(q_{g,a,k}\) groups the proper parabolic terms by Levi.

The named support and realization premises are
[SpectralSupportLaws](Weighted/SpectralSupportStatement.md),
[SpectralPhiLaws](Weighted/SpectralPhiStatement.md) and the
`WeightedPadic` statements on height support, Paley–Wiener realization,
weighted character maps and height coordinates. Together these give
the entry characterized by \(T_{i,y}(\phi_l^g f)=J_l^g(i,y,f)\).
The coefficient identity gives conjugation of the maps by uniqueness.
The resulting array is unique, with the compact inclusion on the
diagonal, zero off the order relation and a uniform level bound at
each strict inclusion.

For the point laws and measured presentation of
[TwistedGeometric](TwistedGeometric.md), including its neutral
centralizer measures and dual bottom Levi line, the result also gives
a unique invariant family \(I\) for this array. The compact row at
\(g\) is the sum over \(l\le g\) of \(I_l\) evaluated on the compact
theta transform of the row \(\phi_l\).
