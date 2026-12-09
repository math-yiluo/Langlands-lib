# Bounds for traces of translated smooth tests

Let \(G\) be a Hausdorff second countable real Lie group with a closed linear realization, let \(K\le G\) be a subgroup, and let \(\mu\) be a left Haar measure. Let \(\pi\) be a jointly continuous, topologically irreducible unitary Hilbert representation of \(G\) that is admissible on \(K\). Write \(\pi(f)\) for integration against a smooth compactly supported complex function \(f\), and assume every such integrated operator is trace class.

Fix a family \(a_i\in G\) and a real weight \(w_i\). Suppose that for each pair of tests \(f,g\) there is a constant \(B\ge 0\) such that \(\|\pi(f)\pi(a_i)\pi(g)\|\le B w_i\) for all \(i\). Then `translatedTraceBound` gives, for each test \(f\), a constant \(C\ge 0\) such that
\[
\big|\operatorname{tr}(\pi(f(a_i^{-1}\cdot)))\big| \le C w_i
\]
for all \(i\).

The Dixmier–Malliavin factorization, applied twice, expresses \(\pi(f)\) as a finite sum of three integrated factors. Left translation inserts \(\pi(a_i)\) on the left. Trace cyclicity moves the last factor to the front, placing \(\pi(a_i)\) between two fixed integrated factors. The middle integrated factor from the original three is trace class. Its Hilbert–Schmidt factorization bounds the trace of its product with an arbitrary bounded operator by a fixed multiple of the operator norm. In a Hilbert basis this follows by bounding each diagonal term by the squared norms of the two Hilbert–Schmidt vector families times the operator norm. Summing over the factorization gives \(C\).
