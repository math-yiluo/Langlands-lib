# Evaluation along a map of schemes over a common base

Let \(\Lambda\) be a commutative condensed ring and \(P\), \(Q\) schemes
over a scheme \(X\). A map \(f\colon P\to Q\) over \(X\) pulls
coefficient functions back, from the direct image of the regular
module on \(Q\) to that on \(P\). For a map \(i\) from a coefficient
module on \(X\) to the coefficient pushforward of \(Q\), the adjoint of
\(i\) is the induced map from the pullback of the module to \(Q\) to
the regular module on \(Q\). If the adjoint of \(i\) is an isomorphism,
so is the adjoint of the composite of \(i\) with pullback along \(f\);
this is `coverMap_adjoint_isIso_over`.

Let \(G\) be a finite commutative additive group acting on \(Q\) by
automorphisms \(\sigma_a\) over \(X\), and \(\chi\) an additive
character of \(G\) with values in the global sections of \(\Lambda\).
Assume that \(Q\to X\) is weakly étale, that the order of \(G\) is a
unit in the global sections of \(\Lambda\), and that
\(Q\times_X Q\) is the coproduct over \(a\in G\) of copies of \(Q\)
embedded by \((\sigma_a,\mathrm{id})\). Then the adjoint of the
inclusion of the image of the averaging projector for \(\chi\) is an
isomorphism (`isIso_character_coverAdjoint_over`), by evaluation at the
identity sheet. Consequently, for every \(f\colon P\to Q\) over \(X\),
the adjoint of the image inclusion followed by pullback along \(f\) is
an isomorphism (`isIso_character_coverMapAdjoint`).

For the comparison of eigenmaps, assume instead that \(P\to X\) is
finite étale and surjective, that \(G\) acts on \(P\) over \(X\) so
that two points of \(P\) with values in an algebraically closed field
and the same image in \(X\) differ by the action, and that the order
of \(G\) is a unit in the global sections of \(\Lambda\). Two eigenmaps
for the same character \(\chi\) into the coefficient pushforward of
\(P\), each with invertible adjoint as `CondensedEigenmap` requires,
then have isomorphic domains (`nonempty_iso_of_condensedEigenmaps`):
by `isIso_condensedEigenmap_factor` each identifies its domain with
the image of the projector for \(\chi\), and one isomorphism is
composed with the inverse of the other. Under the same hypotheses, if
\(\chi=\chi_1\chi_2\), eigenmaps for \(\chi_1\), \(\chi_2\) and
\(\chi\) with domains \(M_1\), \(M_2\) and \(N\) give an isomorphism
\(M_1\otimes M_2\simeq N\) (`nonempty_iso_tensor_of_condensedEigenmaps`),
because the product of the first two is an eigenmap for \(\chi\).
