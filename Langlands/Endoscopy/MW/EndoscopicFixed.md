# Rational points of the endoscopic twisted space

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.7, p. 11, give the endoscopic space with both group actions
over the ground field and allow its rational locus to be empty. The
pointwise notion `TwistedSpace` includes nonemptiness.

`EndoscopicFixedStatement` relates these conventions. Take a Galois
extension $k/F$, an affine target group scheme $H$ and an endoscopic
space satisfying `IsInduced` for the given central homomorphism. Its
fixed points admit a `TwistedSpace` structure under $H(F)$ with the
specified compatibility exactly when they are nonempty. This applies
to an algebraic closure in characteristic zero.

`Restricts` requires both left and right actions to be the restrictions
of the geometric actions after extending the group argument to $k$.
It also requires agreement of adjoint automorphisms after extension and
of conjugation on points. The motivation is uniqueness of transport
between two fixed points. It forces their geometric transporter to be
Galois-fixed, so it descends to a rational element by affine Galois
descent. No rational origin is chosen as part of the endoscopic datum.
