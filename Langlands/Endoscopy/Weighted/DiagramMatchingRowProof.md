# Rational diagram coordinates for a regular matching row: the proof

The module `DiagramMatchingRowProof` proves `DiagramMatchingRowStatement`
as the theorem `diagramMatchingRow`. The theorem `diagramMatchingRow_of`
derives the statement from `DiagramLeviRealizationStatement` and
`DiagramGeometricExpStatement`, and `diagramMatchingRow` applies it to their
proofs `diagramLeviRealization` (module `DiagramLeviRealizationProof`) and
`diagramGeometricExp` (module `DiagramGeometricExpProof`, at universe `0`).
`DiagramMatchingParameterStatement` is not used. The argument is the one
sketched on the statement page, for Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, pp. 152–153.

Fix the data of the statement and write $T$ for the hyperspecial twist
`Q.point.twist`, $\eta$ for its base and $\gamma$ for the target point
`C.target (P.L.q j)`. The proof applies `DiagramLeviRealizationStatement`
to the group bound, the Levi model `M`, the twist $T$, the equality
`Q.point.origin` of its origin with the rational integral origin, and the
ambient unit position. This gives the chart bijection onto the points with
rational coordinate, the prime-to-$p$ conclusion for finite order geometric
coordinates, and a `RationalLevi` $\ell$ with the prescribed group and point
maps whose rational coset is the set of points with rational coordinate.
The first two fields of `DiagramRowRealization` are these properties of
$\ell$. The bijection gives, for every point with rational coordinate, a
point `x` of the twisted Levi with that geometric coordinate.

## Covariance

`diagram_conj_iff` shows that the coefficient row admits a diagram at a
rational Levi conjugate of a source point exactly when it admits one at the
point. By `UnramifiedCoefficient.conjugate` the value at the conjugate is the
value at the point times a unit, and `UnramifiedCoefficient.value_ne_zero_iff`
identifies nonzero values with diagrams.

## The locus

`locus_eq` proves that the row locus `P.locus j` is the image of
`O.diagramLocus γ` under any map `point` that agrees with the inclusion on
the geometric coordinates and for which every rational point has a
coordinate preimage. Composing with the field `locus` of the matching
parameter, which identifies `O.diagramLocus γ` with the rational points of
the geometric class of $\exp(Z_0)\eta$, gives the field `locus`.

* A member of the locus is conjugate by some $a\in M$ to a summand
  representative (`MatchingRepresentatives.covers`). The summand is the
  inclusion of a source point with a diagram (`LeviMatching.Presents`). By
  `P.L.conj` the member is the inclusion of the conjugate source point, which
  has a diagram by covariance. The field `frame` of `DiagramLevi` puts its
  geometric coordinate into `O.diagramLocus γ`.
* Conversely, a point of `O.diagramLocus γ` has a rational coordinate, the
  second condition of `DiagramFrame.Joins`, hence it is the coordinate of a
  point `x`. The fields `converse` and `indexed` of `DiagramRowModel` give a
  diagram at `x` and write `x` as a conjugate of an original source point
  `P.L.p i`. Covariance gives a diagram at `P.L.p i`, so its inclusion lies in
  the locus by `LeviMatching.Presents`, and the field `closed` keeps the
  conjugate in the locus.

## Connected subgroups

`connected_eq` takes the coordinate of the source point of each summand. It
lies in the rational coset of $T$ by `DiagramLevi.source_rational` and the
coset description. The field `neutral` of `DiagramRowModel` gives its
geometric torus part $W$ and expresses the neutral subgroup of the
coefficient as the image of the rational points of $W$ under `M.f`. The
connected subgroup of the summand is the image of the neutral subgroup in
the ambient group (`LeviMatching.Presents`), so it is the image of the
rational points of $W$ under $\ell$, because $\ell$ and the inclusion
composed with `M.f` agree.

## Torsion

For $y\in Y_\eta$ the theorem `transportedTwist` shows that $y\eta y^{-1}$,
that is `B.conj y⁻¹ η`, lies in the rational coset of $T$. By the coset
description it is the coordinate of a point `x`. The semidirect coordinate at
`O.δ` is a multiplicative chart (`diagramCoordinate_chart`), so the
coordinate of $y\eta y^{-1}$ is a conjugate of that of $\eta$ and has finite
order by `Q.point.torsion` (`isOfFinOrder_coordinate_conj`). The second
conclusion of `DiagramLeviRealizationStatement` then gives prime-to-$p$
order of the ambient realization of the inclusion of `x`, which is the image
of $y\eta y^{-1}$ under $\ell$ (`torsion_of`).

## Topological unipotence

The last conclusion of `DiagramGeometricExpStatement`, applied to the
reductive Levi under the group bound and to the exponential of the matching
parameter, shows that a rational point whose image lies in the exponential
image of the domain is topologically unipotent in the rational point
topology. The map $\ell$ on rational points is `M.f` followed by the
inclusion of `P.M`, which is continuous by `DiagramLeviModel.continuous`,
and continuous homomorphisms preserve topological unipotence
(`isTopUnipotent_map`).
