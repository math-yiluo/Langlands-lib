# Sections and higher direct images for the classical morphism of sites

Let \(X\) be locally of finite type over \(\mathbf C\) and let \(R\) be a
commutative ring. The functor `higherDirectImage X R q` is the actual
right-derived functor \(R^q\epsilon_*\) of `directImage X R` from
ordinary module sheaves on \(X(\mathbf C)\) to small étale module
sheaves on \(X\). The adjunction makes direct image left exact and
hence additive. `higherDirectImageZeroIso` identifies degree zero with
`directImage`.

`directImageSectionsIso` identifies étale global sections after classical
direct image with ordinary global sections. The small étale global-section
functor is evaluation at its terminal object. Its image under
`classicalSiteMap` is terminal by finite limit preservation. The top open
also gives a terminal object of the local-homeomorphism site since every
map into \(X(\mathbf C)\) factors uniquely through the whole space. The
isomorphism between the two terminal objects gives the same evaluation
on the local-homeomorphism site. Restriction back to the opens and the
unit of `opensSheafEquiv` give the ordinary evaluation on the top open.

The composite of direct image with étale sections in the Leray argument
uses this identification. The classical-site morphism and its Leray
comparison are described in J. S. Milne, *Étale Cohomology* (1980), III §3,
after Lemma 3.14, printed p. 118 (PDF p. 132, `milne-1980-etale-cohomology`).

`terminalObjectIso` gives the terminal-object comparison used to compute global sections of the direct image.
