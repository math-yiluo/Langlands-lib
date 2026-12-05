# Restriction and evaluation on the classical site

Let \(U\) be an étale object of a complex scheme \(X\) locally of finite type,
and \(Y\) the scheme \(U\) viewed over \(\mathbf C\). An étale object \(V\) of \(Y\) is
also an étale object of \(X\) by composing with \(U \to X\) (`siteMap`).
`classicalSiteMapPostIso` identifies the analytification of \(V\) as an
étale object of \(X\) with the analytification of \(V\) over \(Y\), composed
with the local homeomorphism \(U(\mathbf C) \to X(\mathbf C)\).

`sectionsOnEtaleObjectRestrictionIso` deduces that evaluating the direct
image of a classical sheaf on \(X(\mathbf C)\) at \(V\), viewed over \(X\), agrees
with evaluating the direct image of its restriction to \(U(\mathbf C)\) at \(V\)
over \(Y\). The proof compares the two pushforwards of sheaves along the
isomorphic composite site functors, and uses the equivalence between the
local-homeomorphism site and the ordinary site of opens of
\(U(\mathbf C)\). The isomorphism is natural in morphisms of étale objects
over \(Y\).

`higherSectionsOnEtaleObjectRestrictionIso` is the same comparison in every
derived degree, obtained from `DerivedComparison.rightDerivedCompIso`:
restriction to \(U(\mathbf C)\) is exact and preserves injective sheaves.
`higherSectionsOnEtaleObjectRestrictionIso_spatial` proves that it is
compatible with the restriction maps along morphisms of étale objects over
\(Y\), using `rightDerivedCompIso_hom_commutes`.

`siteRestrictionDirectImageIso` identifies classical direct image followed by restriction with restriction followed by classical direct image.
