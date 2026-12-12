# Galois-equivariant lifts of smooth closed points

A point of the closed fibre of a smooth model over a finite residue extension lifts over a finite étale extension of the completed integers by `exists_unramified_smooth_lift`. Choose an embedding of the finite field into the residue field of the strictly henselian valuation ring in an algebraic closure of the finite-place completion \(F_v\). The induced residue point of the finite étale spectrum admits a unique lift over that strictly henselian valuation ring.

The Galois action fixes the completed base and commutes with the residue map. For each element fixing the residue embedding, the translate of the étale lift has the original base and residue point. Uniqueness fixes the choice of lift for all these elements at once. Composing with the smooth lift proves `exists_residueStabilizer_fixed_localPointLift`, with equivariance expressed by `IsFixedByResidueStabilizer`. Inertia acts trivially on the residue field, so it fixes this integral point.

The \(j\)-th power of geometric Frobenius fixes the image of the degree-\(j\) residue field. Its inverse acts on the residue closure by the cardinality power of that finite field, which is the identity on the embedded field. This gives `exists_equivariant_localPointLift` as a special case. The generic and residue spectrum inclusions both commute with the corresponding Galois maps.
