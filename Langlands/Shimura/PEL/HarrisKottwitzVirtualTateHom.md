# Tate comparison for two virtual twists

`VirtualTwistTateHomStatement` concerns arbitrary twists of the same period
at the same place. For $\ell \ne p$ it asks for each $\mathbb Q_\ell$-linear
intertwiner of their virtual Frobenii to come from
$\mathbb Q_\ell\otimes_{\mathbb Q}\operatorname{Hom}^0(X,Y)$ on the geometric fibre.
It specifies an inclusion in the image of the ambient Hom space. Extracting
rational morphisms that satisfy additional equations is a separate step.

The argument for Hom in R. Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS 5 (1992), Lemma 10.7, p. 406,
uses the product to reduce to endomorphisms. Here `virtualTwistTate` gives
the required endomorphism range inclusion for any twist, without a separate
semisimplicity hypothesis. The statement is derived for that scope.

`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
