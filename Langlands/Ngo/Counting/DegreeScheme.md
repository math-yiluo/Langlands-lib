# A single Frobenius for the counts over finite extensions

`DegreeSchemeStatement` is the separated scheme case of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 8.1.6, pp. 136–138,
in the form used for varying extension degree on p. 140 after Proposition
8.1.13. Let \(G\) be a finite-type commutative group scheme acting on a
separated finite-type scheme \(X\) over a finite field \(k\). Write
\(\sigma\) for geometric Frobenius, \(c\) for projection to the geometric
component group and \(k_n\) for the degree \(n\) extension. Take
\(\ell\ne\operatorname{char} k\) prime.

For every positive \(n\), the groupoid `DegreeTwists` of pairs with
\(p\sigma^n x=x\) has finitely many isomorphism classes and finite
automorphism groups. For each \(\sigma\)-invariant component character
\(\kappa\) over \(\overline{\mathbf Q}_\ell\), the assertion gives linear
automorphisms \(F_i\) induced by geometric Frobenius on the simultaneous
\(\kappa\circ c\) translation eigenspaces of \(H_c^i(X_{\bar k})\). They
satisfy, for every \(n>0\),
\[
 |G^0(k_n)|\sum_{[(x,p)]}\frac{\kappa(c(p))}{|\operatorname{Aut}(x,p)|}
   = \sum_i(-1)^i\operatorname{Tr}(F_i^n).
\]
The left side is `degreeMass`, with the order expressed by fixed points
in the geometric neutral kernel. The right side is `degreeCharacterTrace`.
The quantifiers place the operators before \(n\), as required for
comparison of trace sequences.

The derivation uses Lang surjectivity and the fixed kernel identification
in `DegreeNeutralStatement` to average over components for \(\sigma^n\).
`DegreeGeometricStatement` supplies each twisted fixed count with one
pullback by \(p^{-1}\) and the \(n\)-th power of Frobenius. The resulting
character average gives the trace of the character projector composed
with that power. Frobenius covariance in `CompactTranslationStatement`
and invariance of the character let Frobenius itself restrict to these
spaces, so taking the power commutes with restriction.
