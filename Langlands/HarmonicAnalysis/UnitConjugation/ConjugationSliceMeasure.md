# Haar pushforward in a transverse conjugation chart

Let \(F\) be a proper nontrivially normed field and \(A\) a
finite-dimensional normed associative \(F\)-algebra with an
ultrametric distance and the Borel \(\sigma\)-algebra. The field
and algebra universes are independent. Give \(A\) and its
linear subspace \(C\) additive Haar measures \(\mu\) and \(\nu_C\).
Suppose \(X\in C\) and the image of \(\operatorname{ad}X\)
together with \(C\) spans \(A\).

`ConjugationSliceMeasureStatement` applies to any neighborhood of
\(X\) in \(C\). It chooses closed balls of the same positive radius
about \(1\) in \(A\) and \(X\) in \(C\), with the former contained
in the units and the latter in the supplied neighborhood.
Conjugation \((a,Y)\mapsto aYa^{-1}\) pushes the measure
\(\mu\otimes\nu_C\) restricted to the product of these balls to a
positive multiple of \(\mu\) restricted to a compact open subset
of their image.

`ConjugationSliceMeasureWithinStatement` also confines the ball
of unit coordinates to a prescribed neighborhood of \(1\) in
\(A\). The proof intersects the product neighborhood used in the
small-ball construction with the inverse image of that neighborhood
under the first projection.

The strict derivative at \((1,X)\) acts by
\((T,V)\mapsto TX-XT+V\) and is onto by transversality.
The proof uses a clopen unit neighborhood to extend the conjugation
map continuously across the remaining additive coordinates.
With a right inverse of the derivative, the map on a small ball
is the derivative composed with a perturbation of the identity
whose displacement has Lipschitz constant less than one.
The perturbation pushes Haar to Haar on a translated ball. The
surjective linear map then gives a positive multiple of
restricted Haar. Positivity of Haar on nonempty open sets places
the output compact open set inside the compact chart image.

This is a local measure form of the submersion input in
Harish-Chandra's *Admissible invariant distributions on reductive
\(p\)-adic groups*, §1.6, Lemma 1.19, printed p. 12, which applies
the submersion principle from *Harmonic Analysis on Reductive
\(p\)-adic Groups*, Theorem 11, printed p. 49. For a transverse
Cartan slice it gives a compactly supported locally constant
test density by taking the indicator of the output set.
