# Regular projections at infinity

`KPArchRegularConullStatement` concerns the pure archimedean subgroup of the rank-two trace cover with twist zero. Project to the infinite adelic linear group and evaluate at each infinite place using `KPArchRadial.infiniteCoordinates`. The set where every resulting matrix is regular semisimple is open, and its complement is null for every Borel Haar measure on the subgroup.

The motivation is to approximate smooth compact covering tests by tests with regular projected support when pairing against locally integrable functions. The statement follows from the rank-two Weyl discriminant formula, Fubini's theorem for scalar translates of the first row, and surjectivity of the projection in `KPPureArchimedeanCoverStatement`. It makes no assertion about distributions concentrated on singular elements.
