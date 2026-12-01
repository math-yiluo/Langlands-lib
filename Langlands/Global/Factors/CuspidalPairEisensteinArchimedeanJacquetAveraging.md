# Evaluation coordinates and compact Levi Haar measure

`exists_dual_eq_sum_eval` uses the fact that evaluations separate vectors in an injectively realized function space. Their span in the dual has trivial common kernel and therefore equals the dual when the space is finite dimensional. Every basis coordinate is then a finite combination of evaluations. `continuous_basis_repr` gives continuity of these coordinates for families with continuous point evaluations.

`exists_compact_expansion` applies this argument to the compact orbit of a realized automorphic vector. The realized functions embed linearly and injectively into adelic scalar functions, right compact translation gives continuity at each argument, and the orbit has finite-dimensional span. The module also computes the total mass of `compactLeviHaar` as one and proves invariance of integration under right translation. It uses compact group invariance of left Haar measure and normalization by its total mass.

These are derived ingredients for the compact averaging lift in `CuspidalPairEisensteinArchimedeanJacquetDatum`. The lift is a construction of the Library. It produces adelic sections with prescribed archimedean data and takes the place of the factorization into local Whittaker functions in Shahidi, *On certain L-functions* (1981), proof of Theorem 5.1, pp. 351–352 (PDF pp. 56–57).
