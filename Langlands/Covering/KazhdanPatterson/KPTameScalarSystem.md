# A Hecke character for the top coefficient of a tame system

For any family of unramified parameters, `kpTopCoefficientSystem` takes the elementary coefficient of degree equal to the rank at every index. By `elementaryCoefficient_rank` this is the product of the eigenvalues, independent of their ordering.

For a genuine discrete summand in any positive rank, `KPTraceCoverData.exists_tameSystem_last` relates the highest elementary coefficient of its tame parameters to one Hecke character. The character is trivial on positive real ideles. Given a finite exceptional set outside which the cover is tame and any choice of uniformizers there, the coefficient agrees with the finite uniformizer value of the character at almost all places.

The local lemma `kpFiniteComponent_uniformizer` compares the valuation of the chosen uniformizer to that of `kpFiniteUniformizer`. The equivalence of valuations in `KPFiniteTateFactor` transports the equality between the completion models. The image has the standard adic uniformizer valuation, so `HeckeCharacter.finiteComponent_eq_finiteUniformizerValue` applies at every unramified place.

For the global argument take the character given by `exists_scalarHeckeCharacter`. Discard the finitely many places at which it ramifies and those excluded by `eventually_outsideFixed`. At each remaining place, `outside_mem` and `traceFiniteMap_inclusion` give a nonzero vector fixed by the tame splitting. Apply `tameParameter_last` to its summand and use the local lemma to identify the scalar on the right.
