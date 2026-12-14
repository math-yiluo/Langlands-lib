# Detecting the Frobenius image on a single finite level

`VirtualDieudonne.pull_range` gives a finite test for the image of an
integral pullback along a morphism of towers, using the inverse limit
constructed from a finite Dieudonné realization. If the image at level
`r+1` is the image of the `r`-fold Frobenius at that level, the same
holds on the integral modules.

The image `N` of the `r`-fold Frobenius is a Witt submodule since scalar
Frobenius is invertible. It contains `p^r M` by the relation `FV = p`.
Projection to level `r+1` has kernel `p^(r+1) M`, hence this kernel is
contained in `pN`. Equality of the images on that level therefore gives
equality of their images modulo `pN`. Nakayama's lemma applies to the
finite submodule `N` since `p` generates the maximal ideal of the Witt
ring. Surjectivity of the projections and compatibility with Frobenius
and pullbacks identify the projected images with the stated finite ones.
