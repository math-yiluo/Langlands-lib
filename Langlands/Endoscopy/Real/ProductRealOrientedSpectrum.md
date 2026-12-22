# The spectrum for one special orthogonal class

`OrientedSpectrum φ e` means that the normalized weight cocycle for $e$,
composed with an elliptic lift in the specified coordinates, is conjugate
to $\phi$ by the special orthogonal dual group. The definition admits a
witness for the degree equality and the lift. It depends only on the
section and the exponent on the given shape.

`IsEllipticLift.unique` shows that these particular coordinates determine
the homomorphism. The defining pair actions give equality in the standard
representation. The Weil projections agree, so the common component
matrix cancels and the dual coordinates agree as well. Consequently
`OrientedSpectrum.iff_factors` allows any lift satisfying those conditions.
`Factors.congr` proves invariance under change of cocycle representative.
By `cohomologous_iff_elliptic`, the change is conjugation by a torus element.
Its image under the dual map of the lift multiplies the original conjugator
on the left and yields the required special conjugacy.

Suppose $\phi$ matches the projected trace of discrete data. By the
reflection calculation in `ProductRealOrientation`, a signed exponent or
its reflection belongs to `OrientedSpectrum`, and every member has the
prescribed signed spectrum. For each such signed exponent both orientations
work exactly when $\phi$ is stable. In particular the oriented spectrum is
nonempty, by applying the alternative to the ordered chamber, and equals
the full signed spectrum for stable sections.

Finally `factors_iff_oriented` describes arbitrary cocycles giving this
special class. The forward direction uses the standard image and
`lift_class_iff` to find a normalized representative, then `Factors.congr`
to keep its special class. The exponent is unique because the descended
character on the torus determines it. The reverse direction uses uniqueness
of the lift and transports the factorization back to the given cocycle.
