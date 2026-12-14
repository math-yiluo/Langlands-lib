# Finite places grouped by rational prime

For a number field $F$ and a finite set $t$ of rational primes, `primeBlockEquiv`
identifies the places of $F$ outside the preimage of $t$ with pairs $(q,w)$
where $q$ is outside $t$ and $w$ lies over $q$. The map `assemblePrimeBlocks`
uses this equivalence to turn dependent families on the pairs into families on
places. Its evaluation lemma recovers each entry.

For a finite set $T$ of primes outside $t$, `primeBlockSupport` contains all
places over $T$. Multiplication of complex values over that support equals the
iterated product over $T$ and the places over each member. Adjoining this support
to the preimage of $t$ gives the preimage of the enlarged exceptional set. With
all infinite places included, this gives `divisionTestPlaces` even when those
places are defined by taking preimages through an intermediate number field.

## Origin and proof

These are indexing identities for comparing the support of a factored test with
its regrouping. The inverse pairs a place with its restriction, using
`finitePlacesAbove_under` and `liesOver_under`. The product identity follows by
mapping the finite dependent sum along the equivalence and applying
`Finset.prod_sigma`. For the last identification `finitePlacesAboveTower` gives
that restricting through the intermediate field agrees with direct restriction.
