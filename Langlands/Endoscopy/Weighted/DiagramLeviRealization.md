# The rational Levi chart and finite order in the ambient realization

`DiagramLeviRealizationStatement` is a derived comparison for Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.2 pp. 141–142 and §5.4
pp. 152–153. The source uses the intersection with the twisted Levi to
recognize its prime-to-$p$ elements, then tests support by conjugation in
the ambient group. The statement handles two realizations related by the
common powers of `LeviCoordinates`. It does not include a proof.

The first assertion is that the `WaldspurgerGroupBound` on the Levi forces
every finite order rational point of the Levi to have order prime to the
residue characteristic $p$. In fact an element of order $p$ is topologically
unipotent. For its logarithm, the scaled limit recovering the differential
is eventually zero in each matrix representation. Thus the exponential
series in each such representation gives the identity. The representations
separate rational points. Taking a power reduces any finite order divisible
by $p$ to this case.

`DiagramLeviModel` identifies the rational points with the Levi subgroup of
the ambient group by a continuous group isomorphism. It specifies the
integral intersection and compatibility with the geometric chart. One
rational point of the twisted Levi maps to the given origins on both sides.
The split subgroup defining the Levi centralizes the ambient origin.

Given this model, an ambient unit position and a hyperspecial twist with
the same rational integral origin, the statement gives the following results.

* The geometric chart bijects the twisted Levi with the points satisfying
  the cocycle equation. These are exactly the rational coset through the
  integral origin. Inverting the chart on this coset and applying the
  ambient inclusion gives a `RationalLevi` with the prescribed group map.
* A twisted Levi point with finite order geometric coordinate has ambient
  coordinate of order prime to $p$. Indeed `LeviCoordinates.common` and
  injectivity on the Levi give finite order in the ambient realization.
  The power condition of `AmbientUnitPosition` gives a prime-to-$p$ power
  in the ambient group, since all points differ by left translations and
  normalize the image of the group. The split subgroup centralizes the
  translated Levi point, so this power lies in the Levi. The first
  assertion applies to it.

This reasoning does not require the common exponent itself to be prime
to $p$. Only the original group bound on the Levi occurs in the statement.
