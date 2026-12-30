# Restricting an upper chart comparison to the lifted building

Let \(H/l\) have parahoric building data with common apartments and an
affine root system, allowing rank zero. Let \(K=l^{\rm nr}\) and write
\(A\) for the map into the building over \(K\) arising from an unramified
apartment lift. Suppose an upper chart isomorphism \(E\) is semilinear for
a surjection \(\theta\) on \(H(K)\) which intertwines each coefficient
automorphism over \(l\) with another one. Assume its restriction to
\(H(l)\) is the automorphism \(\varphi\). If \(\Phi\) is a
\(\varphi\)-semilinear building isomorphism over \(l\), then
`GaloisTransport.intertwines_lift` gives \(E A=A\Phi\).

## Proof and sources

The argument concerns the building isomorphisms of Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Axiom 4.1.17 and §9.2.1.
It combines the following results on the reduced building quotient.

* [`exists_translated_liftPoint_of_chartIso`](../../Geometry/Building/UnramifiedDepth/Finite/LiftMatch.md)
  gives a preimage under \(E A\) of each lifted apartment point. Surjectivity
  of \(\varphi\) extends this to every point in the range of \(A\).
* For an apartment vertex \(x\), choose \(z\) with \(E A(z)=A(\Phi x)\).
  Equivariance and injectivity of \(E A\) imply that the sharp fixer of
  \(x\) fixes \(z\).
  [`eq_of_vertex_of_fixed_by_sharpFixer_of_commonApartments`](../../Geometry/Building/IntegerValuationVertexFixedLocus.md)
  gives \(z=x\).
* The lemma `exists_affineLift` gives the affine map on the base apartment
  by `descentAffineMap` and the uniqueness `descentPoint_eq` in
  [KPMoyPrasadUnramifiedLiftTransportProof](../../Geometry/Building/KPMoyPrasadUnramifiedLiftTransportProof.md).
  Thus the two maps on this apartment have affine descriptions in two
  translated upper charts. Moving one chart to the other at two endpoints
  moves the entire segment by
  [`smul_apartmentMap_lineMap_of_two_eq`](../../Geometry/Building/ApartmentQuotientSegment.md).
  Apply [`forall_of_isVertex_of_lineMap`](../../Geometry/Building/TameDescent/FixedPointEmbeddingProperties.md)
  to get equality on the apartment, then use equivariance on translates.
