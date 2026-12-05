# Classical cohomology for an étale coefficient diagram

Let a diagram of complex schemes locally of finite type be indexed
contravariantly by a category. Equip it with an étale coefficient
diagram over a commutative ring \(R\). For an arrow whose scheme map
is étale, `classicalCoefficientCohomologyMap` is the ordinary pullback
on complex point spaces with the analytification of the coefficient
morphism. The coefficient identification is `classicalEtalePullbackIso`.

`classicalCoefficientCohomologyMap_comm` is the naturality square for
the canonical Artin map at this arrow. If all scheme maps are étale
and the canonical Artin comparison is invertible at each vertex in
the selected degree, `classicalCoefficientCohomology` forms a functor
with these ordinary pullbacks. Its identity and composition laws follow
by cancellation against the vertex comparison and the laws of the
étale cohomology diagram. `canonicalCoefficientCohomologyIso` gives the
natural isomorphism with the étale cohomology diagram.
