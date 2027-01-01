# Bounds for the three images in relative adelic cohomology

`RelativeTori.bounds` gives `DescentObstruction.Bounds` for
\(H=\operatorname{im}q_1\operatorname{im}q_2\operatorname{im}q_3\)
in the relative group \(Q\) of \([B\to C]\). It implements the openness
and compact representative steps of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, VII.6.5(2) and VII.6.6, pp. 847–849,
using the auxiliary torus.

## Diagrams required

Take surjective torus morphisms \(X\xrightarrow p Y\xrightarrow n C\),
with geometrically connected fibres for \(n\). In the application
\(X=S\), \(Y=S_\sharp\), \(C=(1-\theta)(S)\), and \(B=S_{\rm sc}\).
Let \(f\) denote `sharpEdge`, the map from \(Y(\mathbb A_F)\) through
\(C(\mathbb A_F)\) to \(Q\). The two compatibility hypotheses are as follows.

* A homomorphism \(a:X(\mathbb A_F)\to Q_2\) satisfies \(f\circ p=q_2\circ a\).
* `IntegralRestriction` specifies open subgroups \(U_i\subset Y(F_i)\)
  containing the coordinates of each adelic point almost everywhere.
  At finite places outside \(V\) it gives maps from \(U_i\) to the factors
  of \(Q_3\). On adelic points trivial at \(V\) and belonging to \(U_i\)
  everywhere else, applying these maps and then \(q_3\) agrees with \(f\).
  This asks for commutation on the whole indicated product. In the source
  \(V\) includes the archimedean places and the maps use integral
  abelianization.

The theorem leaves the construction of these diagrams from the specific
abelianization maps to the application. It imposes no restriction on
\(q_1\) beyond its type. The arithmetic duality and inertia identifications
in `DescentObstruction.Pairings` are separate from these bounds.

## Proof

`Levels.eventually_le` chooses one point of the reference product witnessing
every possible failure of local containment. Its adelic lift belongs to
the prescribed subgroups almost everywhere. Hence there are only finitely
many failures. `Levels.exists_le` takes intersections at those places.

At each selected place prescribe the image of \(p\) on local points,
which is open by `isOpenMap_localMap`. Elsewhere prescribe \(U_i\).
For a point of the resulting product choose local preimages at the
selected places and insert the identity elsewhere. These glue to a point
of \(X(\mathbb A_F)\). Its image under \(p\) accounts for the selected
coordinates and contributes through \(q_2\). Dividing it out gives a point
to which the integral restriction diagram applies. Thus \(f\) maps
the product into \(H\).

`bounds_of_product` uses the open map \(f\) to obtain openness of \(H\).
The restricted product of the groups \(Y(F_i)\), with the resulting
levels, maps openly to \(Q\) by `Levels.assemble` followed by \(f\).
This gives the required reflection of openness and both containments.
`RelativeTori.representatives` supplies a finite compact set meeting all
cosets. The argument needs no Hausdorffness hypothesis on \(Q\).
