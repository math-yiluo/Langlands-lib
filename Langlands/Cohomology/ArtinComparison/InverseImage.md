# Classical inverse image of an étale module sheaf

Let \(X\) be a complex scheme locally of finite type and \(R\) a
commutative coefficient ring. `directImage X R` extends a sheaf on the
opens of \(X(\mathbf C)\) along `opensSheafEquiv` and restricts it along
`classicalSiteMap X`. This gives the direct image from the classical
site to the small étale site.

`inverseImage X R` restricts an étale sheaf to the affine étale site,
takes left Kan extension along the opposite affine classical site
functor, and sheafifies. It then restricts the resulting sheaf on the
local-homeomorphism site to the opens. Essential smallness of the
affine étale site gives the pointwise colimits with coefficients in the
original module universe. The dense-subsite equivalence supplies
sheafification on the local-homeomorphism site from sheafification on
the opens.

`adjunction X R` identifies this inverse image as the left adjoint of
`directImage X R`. The proof composes the Kan extension and
sheafification adjunction with the two equivalences of sheaf
categories. The affine restriction in the right adjoint cancels with
its inverse.

These are the sheaf functors of the comparison morphism in J. S.
Milne, *Étale Cohomology* (1980), III §3, discussion following Lemma
3.14 on printed p. 118 (one-based PDF p. 132, registered source
`milne-1980-etale-cohomology`).
