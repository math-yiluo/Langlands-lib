# Solvable composita with specified prime divisors

Fix an extension \(\Omega/k\) and a predicate \(P\) on natural numbers.
`solvablePrimeClosure P` is the compositum in \(\Omega\) of the finite Galois
extensions of \(k\) with solvable Galois group and all prime degree divisors in
\(P\). The restriction map injects the Galois group of a compositum of two
such stages into the product of their Galois groups. This gives solvability
and the degree-divisor condition for the compositum. The stages are therefore
directed, and a finite set of elements of the compositum lies in a single
stage. The compositum is Galois over \(k\).

`SolvablePrimeClosureDegreeStatement` concerns a finite separable intermediate
field \(L/k\) of prime degree \(\ell\) with \(\neg P(\ell)\). Writing \(C\) for
the compositum, it asserts \([CL:C]=\ell\). The proof takes a primitive
element \(x\) for \(L/k\) and descends the coefficients of its minimal
polynomial over \(C\) to a finite stage \(F\). The tower formula for
\(k\subseteq F\subseteq F(x)\) and the inclusion \(L\subseteq F(x)\) imply
that \(\ell\) divides \([F(x):F]\), since \(\ell\) does not divide
\([F:k]\). The polynomial descended to \(F\) annihilates \(x\), so its
degree is at least \(\ell\). The minimal polynomial over \(k\) gives the
opposite degree inequality over \(C\).

For \(P(q)\) given by \(q=2\) or \(q=3\), this constructs the compositum
used in the degree-five argument of Platonov and Rapinchuk, *Algebraic Groups
and Number Theory* (1994), §6.8, printed pp. 386–387, and proves that adjoining
a degree-five extension retains degree five there.
