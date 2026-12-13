# Detecting the trace of a quotient

Fix a Haar measure and a Schwartz–Bruhat test function. For smooth complex representations $P$ and $X$, `TraceSupportedOn` means every admissible irreducible subquotient of $P$ with nonzero trace on the test is isomorphic to $X$.

Suppose $P$ has finite length, both representations are admissible, and $P$ maps onto $X$. Under this support hypothesis, a zero trace on $P$ forces a zero trace on $X$. Indeed, split off the quotient by exact additivity and use `CompositionFactorCharacter` to expand the kernel trace. Its irreducible factors also occur as subquotients of $P$. Discard the zero terms. By invariance of distribution characters under equivalence each remaining term equals the trace on $X$. If there are $s$ such terms, the total trace on $P$ is $(s+1)$ times the trace on $X$, giving the conclusion over the complex numbers.
