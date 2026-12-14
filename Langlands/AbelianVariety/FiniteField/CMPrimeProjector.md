# A projector for one prime in the reduction modulo p

`Langlands.AbelianVariety.exists_primeProjector` constructs an element \(x\) of the integers of a number field that is idempotent modulo \(p\) and reduces to one exactly at the specified prime \(w\) among the primes above \(p\). If \(w\) does not lie above \(p\), the selected set is empty. This lemma isolates a single local multiplicity in the CM type computation.

The quotient by \((p)\) is finite and hence Artinian. Its prime spectrum is discrete. The set of points whose prime ideal contracts to \(w\) is therefore clopen and is the basic open of an idempotent. Lift that idempotent to \(x\). Every prime above \(p\) gives a point in the quotient spectrum, and membership in the basic open means \(x\) lies outside the prime. Since \(x(x-1)\) lies in the prime, this is equivalent to \(x-1\) lying in it. The argument allows nilpotents in the quotient and thus applies to ramified primes.
