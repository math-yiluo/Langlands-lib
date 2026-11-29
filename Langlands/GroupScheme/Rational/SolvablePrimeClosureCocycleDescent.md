# Finite descent from a solvable-prime compositum

Fix a field \(K\), an affine group scheme of finite type over \(K\), and
a predicate \(P\) on primes. Let \(C\) be `solvablePrimeClosure P` in the
separable closure of \(K\). `SolvablePrimeClosureCocycleDescentStatement`
asserts that a natural cocycle on a finite Galois field cover of \(K\) that
becomes trivial over \(C\) becomes trivial over some finite stage of \(C\).

Base change of the cocycle to \(C\) and refinement to the separable closure
give a coboundary point satisfying the equation on the automorphisms fixing
\(C\). Finite type lets the point descend to a finite extension. Take a
finite Galois extension \(M/K\) in the separable closure containing that
field and the original coefficient field. The fixed-field restriction
theorem shows that the automorphisms of \(M\) which lift to automorphisms
of the separable closure fixing \(C\) are exactly those fixing \(C\cap M\).
The descended point satisfies the coboundary identities for \(M/(C\cap M)\).
The scalar extension and faithfully flat refinement comparisons transfer
triviality to the full base-changed cover over \(C\cap M\).

The finite Galois extension \((C\cap M)/K\) is a stage of the compositum.
A primitive generator lies in a finite stage \(F\), and restriction from
\(\operatorname{Gal}(F/K)\) gives solvability. The degree of \(C\cap M\)
divides the degree of \(F\). The corollary
`isTrivial_of_solvablePrimeClosure_of_baseChangePullback_isTrivial` combines
this with finite solvable-tower descent to return to \(K\), assuming the
prime-degree vanishing cases at finite intermediate fields.

The specialization to \(P(q)\) given by \(q=2\) or \(q=3\) implements
the descent from the maximal solvable \(\{2,3\}\)-extension in Platonov
and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed
pp. 386–387.
