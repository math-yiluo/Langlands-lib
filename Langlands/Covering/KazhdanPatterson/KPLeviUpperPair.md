# Upper unipotent pairs in the inducing diagram

`kpUpperBlockTuple B v` extracts the diagonal blocks of an upper unitriangular matrix. Strict monotonicity of the index within each block gives upper triangularity and the diagonal entries remain one.

`kpLeviProjection_project` computes the linear image of the covered Levi projection by removing the lifted radical factor. `kpLeviHalfModulus_eq` uses `kpParabolicTriple_modulus` to compare the covered and linear half moduli on the Levi.

`kpInducingDiagram_upper` supplies the upper unipotent lifts for `KPLeviPresentation.Compatible`. Take the upper unitriangular power root of the prescribed element. The tuple of lifted diagonal blocks of that root belongs to the common power subgroup since all determinants equal one. Its image and the Levi projection of the lifted root project to the same block diagonal matrix. The central kernel is killed by the degree, so the two elements have equal powers of that degree. This gives the required pair by taking powers and using identity scalar factors. The block components stay in the images of the unipotent splittings. The Levi modulus of the root is one by the determinant calculation, hence the weight of the pair is also one.
