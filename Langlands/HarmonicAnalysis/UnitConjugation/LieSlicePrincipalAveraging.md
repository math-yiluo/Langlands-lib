# Principal fiber averaging on a Lie algebra slice

Let \(B\) be a closed subalgebra of a Hausdorff topological algebra
\(A\) over a field \(F\), with its subspace ring topology. Let
\(U\subset B\) be invariant under \(B^\times\) and let \(\Omega\)
be the conjugation saturation of \(U\) in \(A\). Suppose \(A^\times\)
and \(U\) are locally compact and totally disconnected, and
\(B^\times\) has its Borel measurable structure. Assume the
conjugation map \(\pi(g,y)=gyg^{-1}\) is open as a map into \(A\)
and each ambient unit conjugating one point of \(U\) to another
belongs to \(B\). For every left Haar measure \(\mu_B\) on
\(B^\times\), `lieSlicePrincipalAveraging` gives the map
\[
P a(\pi(g,y))=\int_{B^\times}a(gh,h^{-1}yh)\,d\mu_B(h)
\]
is a surjective linear map from the Schwartz–Bruhat space of
\(A^\times\times U\) to that of \(\Omega\).

If \(\pi(g,x)=\pi(k,y)\), then \(g^{-1}k\) transports \(y\) to \(x\),
and its inverse transports \(x\) to \(y\). The transporter hypothesis
puts both in \(B\), so \(g^{-1}k\) comes from a unit of \(B\).
Conversely, each diagonal translate by a unit of \(B\) stays in the
same fiber. `sliceConjugationToSaturation_fibers` gives this description for principal
product averaging. The inclusion \(B^\times\to A^\times\) is a closed
embedding, and the range restriction of \(\pi\) is continuous, open,
and surjective. Applying `SchwartzBruhat.exists_principalProductAveraging`
gives `lieSlicePrincipalAveraging`.

In Harish-Chandra's *Admissible invariant distributions on reductive
p-adic groups* (AMS, 1999), Corollary 2.3, printed pp. 14–15,
constructs a centralizer slice at a semisimple element on which the
transverse adjoint determinant does not vanish, so that the
conjugation map of the slice is submersive. The proof of Lemma 3.9,
printed pp. 23–24, invokes a surjective map on test functions for
that submersion through its reference [21, Theorem 11, p. 49]
(Harish-Chandra, *Harmonic analysis on reductive p-adic groups*,
notes by G. van Dijk, Springer Lecture Notes in Mathematics 162,
1970), and characterizes it by an integral identity for the volume
measures of the source and the target. The statement here is a
derived counterpart of that test-lifting step. It takes the openness
of the conjugation map and the transporter condition as hypotheses,
and it obtains a surjective test map by averaging along each fiber
against a left Haar measure on \(B^\times\). It does not compare this
Haar average with the volume-normalized map of the source.
