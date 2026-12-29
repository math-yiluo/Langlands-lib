# Chamber charts from invariant integral rows

Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123 consider
chamber expansions near a semisimple element. This construction gives
`ArchOrbital.Chamber` for rows expressed through the ordinary connected
group invariant integral on a Cartan.

`Cell` indexes the nonempty imaginary sectors. In each one, `directions`
excludes the kernels of **all** the positive roots singular at the base,
including real and complex roots. These directions form an open set.
Density of regular points in exponential coordinates proves nonemptiness.
The local root character formula shows that all sufficiently small points
in this set exponentiate to regular points after translation by the base.
Positive scaling preserves the set, so each such ray works for evaluating
germs.

`Rows` specifies a continuous map from tests into the Harish-Chandra
Schwartz space, an orbital index function in exponential coordinates,
and one nonzero complex scalar per sector. It assumes that, for each test,
regular evaluations agree near zero within `directions` with the invariant
integral of the mapped test times that scalar. These assumptions concern
values on regular points and continuity of the test map.

`Rows.chamber` chooses one test representative for each quotient element
and uses the scaled smooth sector extension for that representative.
`Rows.homogeneous_eq` identifies the homogeneous coefficients for any
two representatives along each allowed direction. Their restrictions to
the positive ray agree as germs, so `RayJet.coeff_congr` applies.
Consequently the continuity proved for Schwartz tests in `ChamberCayleyJet`
passes through the test map without a continuity hypothesis on the choice
of representatives. `chamber_agrees` records agreement on the open set
near zero. If each resulting chamber appears as an outside chart of an
elliptic family, `Rows.charted` gives the higher split rank comparison
`Source.Charted` with the inverse sector scalar.
