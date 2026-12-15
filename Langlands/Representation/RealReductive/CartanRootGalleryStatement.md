# A gallery from a chamber to its opposite

`Langlands.RealReductive.CartanRootGalleryStatement R` concerns a root frame $B$ of a θ-stable Cartan and a real linear functional $f$ separating the root labels together with zero. It gives a `Gallery` with $n$ crossings, enumerating the positive and negative basis indices by `Fin n` so that matching positions have opposite roots.

The initial chamber functional is $f$. After $n$ crossings its strictly positive indices are exactly those initially negative. At step $k$, the initially positive root at position $i$ is still positive precisely when $k\le i$. Each crossing comes with a root triple for the chosen basis vector and a wall functional satisfying `Crosses` for the two consecutive chambers. Thus the wall-positive indices are retained and only the chosen root changes to its opposite.

This is the application of the elementary ordering of distinct rays to reduced Cartan roots, with the data needed to iterate the single-wall determinant calculation.
