# Compatibility of the classical adjunction with étale restriction

Let \(X\) be a scheme locally of finite type over \(\mathbf C\), and let
\(U\to X\) be a small étale object. Write \(Y\) for \(U\) with its structure
as a complex scheme. Coefficients are sheaves of modules over a
commutative ring \(R\).

`siteRestrictionDirectImageIso` from `EtaleObjectRestriction` identifies classical direct image
followed by étale restriction with restriction of the classical sheaf
followed by classical direct image at \(Y\). It is induced by
`classicalSiteMapPostIso` on the two small étale sites and the equivalence
between sheaves on local homeomorphisms and on opens.

`inverseImageRestrictionIso_unit` relates the units of the classical
inverse-image adjunctions at \(X\) and \(Y\). Restricting the unit at \(X\)
and composing with the direct-image comparison and the direct image of
`inverseImageRestrictionIso.hom` gives the unit at \(Y\).

The proof uses `classicalSiteMapBaseChangeIso_mate` to relate the
postcomposition and base-change isomorphisms on the sites. Evaluating the
sheaf counit square at an étale object reduces it to the unit identity
of the site adjunctions. The equivalence between sheaves on opens and
on local homeomorphisms cancels by its triangle identity. Conjugation
of the iterated adjunction mates identifies
`inverseImageRestrictionIso.inv` with the mate of
`siteRestrictionDirectImageIso.hom` under the classical adjunctions.
The unit formula for this mate gives the stated equality.
