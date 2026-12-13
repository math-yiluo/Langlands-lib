# Regrouping division tests over the rational places

Let $t$ be a finite set of rational primes. `divisionTestPlaces E F t` consists of all infinite places of the CM field $F$ and the finite places over $t$, taking the preimage first in the real subfield $E$ and then in $F$. For local tests $\varphi_w$ over $F$, `regroupDivisionTest` forms the following tests over the rational places.

* At infinity, multiply the local tests in the signature charts over the real embeddings of $E$.
* At a finite prime $q$, take the product over $v\mid q$ of `finiteDivisionProduct` for $v$, using the components of `placeFactorsFinEquiv`.

Given a CM section, `prod_regroupDivisionTest` proves equality of the two products at the selected places, evaluated on corresponding division adeles. `HasCompatibleDivisionLevels` requires that at each $q$ outside $t$, membership of the rational component in its level be equivalent to membership of every CM component above $q$ in its own level. Under this hypothesis `isAdelicFactorization_regroupDivisionTest_iff` identifies the two restricted product descriptions of the adelic test, including the zero values outside the levels. The level compatibility is an explicit hypothesis of this result.

## Origin and proof

The product identity combines `realDivisionProduct_atPlace` with `finiteDivisionProduct_atPlace`. For the finite part, `prod_exceptionalPreimage` groups by the map taking a prime to the prime below it, using `Finset.prod_fiberwise_of_maps_to` and a bijection of each fibre with `FinitePlacesAbove`. Apply the lemma to each step of the tower. For the unselected places, the two membership conditions agree by taking the primes below each CM prime in one direction and lifting through both fibres in the other. The factorization equivalence then follows by expanding the indicators after the change of variables `divisionRationalAdelicEquiv`.
