# Primitive covectors of affine commutative group schemes

For an affine commutative group scheme \(G\) over a perfect field \(k\) of
characteristic \(p\), `DieudonneCovectors.ofGroupScheme` takes the primitive Witt
covectors in its coordinate Hopf algebra. The module has Frobenius and
Verschiebung inherited from the covectors. `pullbackCovector` sends a group
homomorphism \(G\to H\) to a Witt-linear map from the module of \(H\) to the
module of \(G\). Pullback respects identities and reversed composition, and it
commutes with Frobenius and Verschiebung.

To check additivity, evaluate the homomorphisms at the universal affine point
of \(G\). The sum of the homomorphisms evaluates to the product of their
values. Under the equivalence between affine points and coordinate algebra
maps with convolution, this product is the convolution of the two Hopf
pullbacks. Applying convolution to a primitive covector adds the two
covector pullbacks. In particular, pullback along an integer multiple acts
as that integer multiple of the corresponding operator.

The covector module and its functoriality are the construction in Jean-Marc
Fontaine, *Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977),
Chapter III, §§1.2–1.5, pp. 125–129. The proof uses the affine coordinate Hopf
algebra of the given group scheme and the universal point to obtain the
convolution calculation.
