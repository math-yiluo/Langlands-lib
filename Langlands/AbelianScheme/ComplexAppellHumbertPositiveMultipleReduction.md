# The ample Appell–Humbert multiple from Chow's theorem

The reduction assumes `CompactImmersionZariskiClosedStatement`.

`ComplexExponential.torusPoint` identifies the quotient by the full period lattice with the complex points of the abelian scheme. The comparison of uniformizations expresses the supplied exponential as the analytic exponential precomposed by a complex linear isomorphism. The torus projection is locally an analytic diffeomorphism, so the resulting map on the quotient is analytic.

`exists_projectiveMorphism_of_theta` descends the projective theta map to the torus. Its graph lands in the product of the abelian scheme and projective space. The second projection recovers the theta embedding, giving injectivity and injectivity of the differential of the graph map. Chow's theorem gives the graph as the complex points of a Zariski-closed subset of the product. The algebraic closed-graph theorem then constructs the morphism with these projective coordinates on complex points.

`complexAppellHumbertPositiveMultiple_of_compactImmersion` applies this construction to the theta functions of a positive form. Injectivity on complex points implies local quasi-finiteness, and properness makes the projective morphism finite. The pullback of the ample degree-one twist is therefore ample. Its exponential coordinate transforms by the Appell–Humbert factor of six times the original form with semicharacter `1`.

The proof uses the theta embedding and Chow's theorem as in Mumford, *Abelian Varieties*, Chapter I, §3. It applies Chow's theorem to a graph so that the line bundle is constructed on the given abelian scheme and the transformation law holds along the supplied exponential.
