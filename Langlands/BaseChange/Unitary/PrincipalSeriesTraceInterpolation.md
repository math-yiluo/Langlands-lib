# Simultaneous interpolation of elementary traces

`regularMonoid` consists of the upper torus points that are regular positive with regular positive norm, together with the identity. Assume a point $z$ regular positive on both sides exists. Given any torus element $x$, multiplying $x$ by a sufficiently large positive power of $z$ makes each of the finitely many root pairings on each side positive. This proves the shift condition for character interpolation.

`exists_regularFunctional` restricts a function to the translate by $z$ of this monoid and divides by the nonzero elementary factor at the norm. Shifted character interpolation then assigns arbitrary prescribed values to the resulting characters. This linear functional only uses values at regular points with regular norm.

`testValues` evaluates a function of tests on the elementary test at a torus element, assigning zero if the support condition fails. `exists_traceInterpolation` prescribes the spherical coefficient to every upper character. On the ordinary side the character in each term is precomposed with the norm, and on the twisted side the linear functional acts on the fixed characters. The two expansion properties make the functional return the respective spherical values.

`replace_regular_traces` applies linearity to compare finite sums on both sides. A summand can also be handled by vanishing of both the spherical value and the regular test values. This is the interpolation step in the argument for Labesse (1990), Proposition 9.
