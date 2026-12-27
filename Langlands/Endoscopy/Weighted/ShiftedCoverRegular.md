# Regularity of the refined representatives on a shifted Levi

This is a consequence of the covering construction of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§4.3–4.4, applied to
the shifted points in §5.4. `CentralizerCover.ShiftedProjection` describes
the ordinary and covering coordinates for a rational orbit refinement.
It requires regularity of the ordinary representatives in the connected
centralizer. On the stable set the image of the projection differs from the
ordinary vector by a fixed translation central in that centralizer.

For `translate`, stability gives the lifting equation at any rational
translate. Differentiating the commutative square of the covering Levi
and the ambient cover shows that the difference of the ambient vectors
is precisely the image of the translation. Rational conjugation preserves
`RegularTorus`. The chosen torus model supplies the cover reduction and
Lie projection, so `CoverDifferential.regular_lift` gives regularity in
the ambient simply connected group.

The refined point uses the inverse of the orbit transporter. Equivariance
of the refinement moves this inverse through the projection, and
`refined_regular` follows from `translate`. For finitely many initial
classes, `representatives` keeps the finite sum of the transporter index
types. Each vector comes from the common covering Levi and its full
centralizer is a maximal torus.
