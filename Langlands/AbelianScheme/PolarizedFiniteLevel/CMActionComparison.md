# Comparison of forms with prescribed CM adjoint

Let a CM field $M$ of degree $2g$ act up to isogeny on a $g$-dimensional
abelian variety over an algebraically closed field. Fix a rational
polarization and a CM trace basis. For a prime invertible in the base,
`exists_cmAverage_factor` expresses any rational map to the dual inducing
the complex conjugation adjoint relation as the averaged polarization
precomposed with an element of $M$. The map can be zero, and this result
imposes no sign condition on the element.

`rationalPolarizationIso` packages a rational polarization as an isomorphism
in the rational category. Its inverse is obtained by clearing denominators,
inverting the resulting isogeny in the rational category, and scaling back.
Apply this construction to the polarization from `cmAverage_isRationalPolarization`.
The common adjoint identity implies that the given map followed by the inverse
commutes with the field action. The assertion follows by `fullDegreeCentralizer`.

For use with rational maps of abelian varieties the module also proves
`rationalPullback_adjoint`. An intertwiner for two pairs of endomorphisms
transports the adjoint identity to the pullback form, by contravariant
functoriality of the dual.
