# Chamber coordinates on the actual inducing modules

The maximal and refined integrals in AGIKMS, Theorem 6.5.1, are
compared after identifying the inducing representations and their
Weyl translates. `Mixed.IntegralDiagram.coordinates` makes those
identifications directly on a given diagram of standard integrals.

`ChamberCoordinates.reindex` regards a smooth representation as a
representation of the same Levi in an equal parabolic. Its underlying
vectors are unchanged. `sectionEquiv` induces a coefficient equivalence
pointwise on normalized sections. The source maps use the identity.
On a translated target the inverse of the Weyl coefficient identification
is equivariant because the two lifts have the same representative.
The resulting map is the identity on values for the maximal translate.
For the refined translate it undoes exactly `bottom.change.identify`.

The value maps of the two long images must match under the inducing
identification at the origin of the mixed parameter space. The fixed
identification of `WeylChange` propagates this one condition along the
exponent line. The inverse formula then proves the common embedding
condition and `coordinates_identify` on all lower inducing vectors.

`translatedLevi` identifies the lower target Levi by conjugation.
`simultaneous` uses this and the source Levi and radical identifications
to construct both integral tests in the resulting coordinates. It uses
the compact projection property, both orbit laws with the common
mass, the common lift, the maximal value formula and the refined scalar
at a point in the initial region. The images and their compatibility
at the origin are inputs. No equality between the composite operators
is used.
