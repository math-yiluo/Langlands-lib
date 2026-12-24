# Real conjugacy of regular rotations

Suppose $\delta,\gamma$ are real orthogonal elements whose complex extensions in the charts $E,B$ are $R_E(t),R_B(u)$, and suppose `denominator t ≠ 0`. By `real_conjugate_iff_planeMatch`, real special orthogonal conjugacy holds exactly when some signed permutation $p$ satisfies `RealPlaneMatch`. This predicate requires all three conditions below.

* $t=\operatorname{act}(p,u)$.
* The plane change from $E$ to $B$ associated to $p$ has determinant one. This includes the determinant of the transition of charts.
* The permutation carries each source plane to a target plane of the same real sign.

For sufficiency use `planeChange_real_iff` with correction one. The map descends to a real orthogonal isometry with the same determinant. The intertwining equation follows from `planeChange_intertwines` and uniqueness of the restriction to real vectors.

For necessity, complexify a real conjugator by applying `realEllipticComplexification` to the chart transported by it. The resulting transition extends the given real map. Use `soConjugate_iff_planeChange` for the first two conditions. To prove the last one, `planeSigns_eq_of_real` compares the Hermitian lengths of a nonzero first-axis vector and its image under the original complexified isometry. Each length is the real part of the pairing with the conjugate vector. They agree since the isometry commutes with conjugation.

In detail, the trace $a+a^{-1}$ of the eigenvalue $a$ of a vector determines its supporting plane. In any other plane each coordinate vanishes by the eigenvalue equation and the nonzero Vandermonde factor. This holds also in the target by `denominator_act`. On one plane the length is its real sign times the sum of the two squared norms, a strictly positive factor for a nonzero vector. The proof uses `pair_length` and `sign_eq` from `RealEllipticOrbitProof` with this support argument for ordinary rotations. It only requires distinct traces across planes and allows a self-inverse eigenvalue within a plane.
