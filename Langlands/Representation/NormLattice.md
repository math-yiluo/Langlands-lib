# The norm image and invariant forms

Let a group \(W\) act on an abelian group \(X\) through \(\tau\), and
let \(H\) be a finite subgroup. Write \(N(x)=\sum_{h\in H}\tau(h)x\).
The module defines `normLattice` as the image of \(N\) and
`normProjection` as the surjection from \(X\) onto it. Right translation
permutes the terms of the sum, so this surjection is \(H\)-invariant.

For a field \(K\), `invariantForms` is the subspace of additive maps
\(X\to K\) invariant under \(H\). When \(|H|\ne 0\) in \(K\),
`normFormsEquiv` gives the \(K\)-linear equivalence
\[
 \operatorname{Hom}_{\mathbb Z}(N(X),K)
 \ \simeq\ \operatorname{Hom}_{\mathbb Z}(X,K)^H
\]
by pullback along the norm projection. Injectivity follows from its
surjectivity on elements. For an invariant form \(f\), restrict \(f\) to
\(N(X)\) and divide by \(|H|\). This gives a preimage because
\(f(N(x))=|H|f(x)\).

If \(X\) is finite free over the integers, the image \(N(X)\) is also
finite free. By scalar extension the left side is the dual of
\(K\otimes_{\mathbb Z}N(X)\), so `finrank_invariantForms` identifies
the dimension on the right with the integral rank of \(N(X)\).

This is an elementary auxiliary calculation for the toric rank drop at
the end of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §3.8, p. 49. Taking \(X\) to be the
character lattice and \(H\) the inertia image relates a free quotient of
the lattice to the fixed subspace of the toral Lie algebra.
