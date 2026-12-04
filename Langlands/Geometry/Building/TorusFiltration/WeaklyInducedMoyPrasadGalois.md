# Galois equivariance of the comparison for weakly induced tori

Let \(F\) be a nonarchimedean local field, \(K=F^{\mathrm{ur}}\) with
integers \(O\), and \(S\) an \(F\)-torus whose base change \(T=S_K\) is
weakly induced. For \(0<r\le s\le 2r\) the module `WeaklyInducedMoyPrasad`
constructs the comparison

\[
e=\texttt{minimalCongruentMoyPrasadOfWeaklyInduced}\colon
T(K)_r/T(K)_s\;\simeq\;\mathfrak t(K)_r/\mathfrak t(K)_s
\]

of the minimal congruent point and Lie quotients. The group
\(\operatorname{Gal}(K/F)\) acts on \(T(K)\) through the coefficients
(`rationalConjugate F K S.toGrp σ`) and semilinearly on
\(\operatorname{Lie}(T)(K)\) (`Lie.baseChangeGaloisEquiv F K S.toGrp σ`,
read through `GenericLie.equiv`). The affine instances in the Lean theorem
follow from \(S\) and \(T\) being tori (`SplittingAssembly.isAffine_of_isTorus`).

## Main theorem

The theorem `minimalCongruentMoyPrasadOfWeaklyInduced_galois` proves
`WeaklyInducedMoyPrasadGaloisStatement`. It starts with \(g\in T(K)_r\)
and \(X\in\mathfrak t(K)_r\) such that \(e[g]=[X]\).
It proves that \(\sigma g\in T(K)_r\), \(\sigma X\in\mathfrak t(K)_r\),
and \(e[\sigma g]=[\sigma X]\) for every \(\sigma\in\operatorname{Gal}(K/F)\).
It uses the representative formulation of the second clause of
`MinimalCongruentMoyPrasadGaloisStatement` with \(e\) fixed to the
constructed isomorphism. The range includes \(r=s\), where both
quotients are trivial.

## Proof

Fix a `WeaklyInducedFactorization F T` through an induced torus \(U\)
with homomorphisms \(i\colon T\to U\) and \(j\colon U\to T\), composite
\(j\circ i=[d]\), and \(d\) prime to the residue characteristic. The
comparison is \(e=d^{-1}\,L(j)\,e_U\,P(i)\), where \(P\) and \(L\) give the
maps on the point and Lie quotients and \(e_U\) is the induced comparison.
The same \(e\) results from every factorization. Write \(R(g,X)\) for
`TorusMoyPrasadCharacterRelation F T s g X`, the condition that each geometric
character \(\chi\) gives \(\chi(g)-1-d\chi(X)\) of valuation at least \(s\).

1. To prove `moyPrasadAddEquiv_mk_of_characterRelation`, start with
   \(g\in T(K)_r\), \(X\in\mathfrak t(K)_r\), and \(R(g,X)\). The relation
   maps along \(i\) (`TorusMoyPrasadCharacterRelation.map`). On \(U\) the
   induced comparison has a representative \(Y\) of \(e_U[i g]\) with the
   relation (`minimalCongruentMoyPrasadOfInduced_characterRepresentative`),
   and two tangent vectors with the relation for the same point differ by
   the depth-\(s\) lattice
   (`sub_mem_minimalCongruentLie_of_induced_characterRelation`). Hence
   \(L(i)[X]=e_U[i g]=L(i)\,e[g]\) by `moyPrasadAddEquiv_square`, and
   \(L(i)\) is injective (`inclusion_lieQuotient_injective`).
2. In `exists_degree_characterRelation`, for \(g\in T(K)_r\) there is
   \(X_0\in\mathfrak t(K)_r\) with \(R(g^d,d X_0)\). Take \(Y\) as above
   and map the relation along \(j\) to \(j(i g)=g^d\) and \(dj(Y)\).
   Put \(X_0=d^{-1}\,dj(Y)\), using that \(d\) is a unit of \(O\)
   (`isUnit_natCast_fixedFieldIntegers_of_coprime`).
3. In `moyPrasadAddEquiv_mk_of_degree_characterRelation`, \(R(g^d,dX)\)
   gives \(e[g^d]=[dX]\) by step 1. Naturality of \(e\) for
   the endomorphism \([d]\) of \(T\) (`moyPrasadAddEquiv_natural`,
   `minimalCongruentQuotientMap_degree`,
   `minimalCongruentLieQuotientMap_degree`) gives \(e[g^d]=d\,e[g]\), and
   cancellation of \(d\) on the Lie quotient gives \(e[g]=[X]\).
4. For `moyPrasadAddEquiv_equivariant`, let \(\varphi\) be a map of
   \(T(K)\) preserving \(T(K)_r\) and \(\psi\) an additive automorphism of
   \(\operatorname{Lie}(T)(K)\) preserving every \(\mathfrak t(K)_t\), such
   that \(R(x^d,dZ)\) implies \(R(\varphi(x)^d,d\,\psi(Z))\). If
   \(e[g]=[X]\) then \(e[\varphi g]=[\psi X]\). Indeed, with \(X_0\) from
   step 2, step 3 gives \(e[g]=[X_0]\) and \(e[\varphi g]=[\psi X_0]\).
   The difference \(\psi X_0-\psi X=\psi(X_0-X)\) lies in
   \(\mathfrak t(K)_s\).
5. In `TorusMoyPrasadCharacterRelation.galois_pow`, for \(T=S_K\) the
   relation \(R(g^n,nX)\) implies \(R((\sigma g)^n,n\,\sigma X)\) by
   `TorusMoyPrasadCharacterRelation.galois` and because \(\sigma\) acts by
   a group automorphism on points and additively on the Lie algebra.

The main theorem applies step 4 to \(\varphi=\sigma\) on points and
\(\psi=\sigma\) on the Lie algebra (`torusGenericLieConjugate`). The
subgroups \(T(K)_r\) are Galois stable by `minimalCongruentGaloisStable`,
and the lattices \(\mathfrak t(K)_t\) by `minimalCongruentLie_mem_galois`
applied to the theorem `minimalCongruentUnramifiedDescentStatement`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Proposition B.6.9 (printed pp. 673–675, PDF pp. 704–706) uses the split
comparison \(1+x\mapsto x\) and its compatibility with extension of
scalars. This calculation supplies the character test on the induced
torus. The proof of Proposition B.6.6 (printed pp. 671–672, PDF pp. 702–703)
describes the norm on the induced Weil restriction. Composing restriction
with norm gives multiplication by the extension degree and hence the
factorization above. Corollary B.10.13 (printed p. 692, PDF p. 723) identifies the
minimal congruent and standard filtrations for weakly induced tori.
The proof of Theorem 13.5.1 (printed pp. 475–476, PDF pp. 506–507)
uses B.6.9 for the torus under condition (1) and uses Galois equivariance
over \(K\) for descent to the base field. The Lean proof implements the
torus equivariance via the character relation between \(g^d\) and \(dX\).

Kaletha–Prasad, *Corrections and additions to Bruhat–Tits theory, a new
approach* (1 November 2024), `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
Remark B.10.15 (p. 50) gives stability of the minimal congruent point
filtration and descent of the smooth integral models used for Lie
lattice stability.
