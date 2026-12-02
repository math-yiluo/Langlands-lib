# Free complexes for residue cohomology at a separably closed point

Let \(s=\operatorname{Spec} k\) for a separably closed field \(k\), and let
\(\mathcal O_E\) and \(\kappa_E\) be the integers and residue field of a finite
intermediate extension \(E/\mathbb Q_\ell\) in
\(\overline{\mathbb Q}_\ell\). Write \(R\) for the universe-adjusted copy of
\(\mathcal O_E\) and \(q\) for `integralPointResidueHom`, the residue
homomorphism in the point sections coefficient universes.

`IntegralPointResidueModelStatement` concerns an integral pro-étale complex
\(K\) on \(s\) and a cochain complex \(P\) of free \(R\)-modules with a given
isomorphism from \(P\) to the derived integral point sections of \(K\) in
\(D(R)\). In each integer degree the statement gives existence of an
isomorphism of \(\kappa_E\)-modules
\[
H^i\bigl(\mathrm{R}\Gamma(s_{\mathrm{pro\acute et}},
                    K\otimes^{\mathrm L}\kappa_E)\bigr)
  \cong H^i(\kappa_E\otimes_R P).
\]
The tensor product on the right is formed termwise. Termwise freeness
suffices, so the statement also applies to complexes without a boundedness
or finite rank hypothesis.

The proof `nonempty_pointResidueCohomologyModelIso` chooses a generator \(\pi\)
of the nonzero maximal ideal of \(\mathcal O_E\). The extension–restriction
unit for \(q\) on any \(R\)-module is surjective and has kernel the multiples
of \(\pi\). This uses the unit kernel and surjectivity lemmas in
`WeilConjectures.RingTheory.QuotientLevelTor`. Multiplication by \(\pi\) is
injective on the free terms of \(P\). The resulting short exact sequence of
complexes gives a distinguished triangle in \(D(R)\). The isomorphism
from \(P\) to the integral sections intertwines the two scalar multiplication
maps by naturality. The triangle isomorphism lemma extends the isomorphism
on the first two objects to the third, using the point residue triangle
from `IntegralPointResidueComparison`.

Taking degree \(i\) cohomology and using exactness of restriction of scalars
gives an \(R\)-linear isomorphism of the two restricted
\(\kappa_E\)-modules. Surjectivity of \(q\) then makes this isomorphism
\(\kappa_E\)-linear. This kernel and triangle calculation is the origin of
the comparison.
