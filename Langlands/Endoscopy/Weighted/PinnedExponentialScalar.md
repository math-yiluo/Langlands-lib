# The absolute scalar at the initial shifted exponential

The transfer comparison in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, uses the absolute normalization of the factor.
This module separates the two extension values from the comparison of
relative factors.

`covering_trivial` applies the source parameter in the matched torus
abelianization to the image of a rational covering point. The matching
square gives a Galois-fixed lift into the simply connected derived group
of the original Levi. Thus the source character is one on that image.
The product of the initial exponential with the image of the negative
covering exponential belongs to the integral model by `residual_mem`.
If the level is contained in the kernel subgroup specified by the source
extension, this proves `initial_trivial`.

The semisimple point in the original Levi coordinates is the translate
of the pinned origin by the integral element defining the centralizer.
This follows from injectivity of the inclusion and equivariance in the
original chart. Consequently `source_lift` reduces the entire source
extension value to its value at the pinned origin.

`Transfer.Normalization` specifies the level inclusion, a realization
of the matched pinning, and a reference calculation on an unramified
torus with the same Weyl bundle. The comparison of relative factors
then gives `scalar`, the source lift at the pinned origin divided by
the target lift at the given argument. `one_iff` describes exactly when
the multiplier is one. `one_of_conjugate` gives a sufficient condition
using a normalized source origin and a target conjugate in the chosen
coset, with the character condition on its conjugator.
