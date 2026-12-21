# Ordinary separation on the norm-one subgroup

Take the trivial twist and both characters trivial. In `ordinaryDatum` the
central determinant is one. Height zero is the norm-one subgroup and the
fibre measure is the image of the Haar measure `fibreHaar` under inclusion.
The normalization is fixed by the chosen coordinates $e$ on the real
character dual, Euclidean volume and the ambient Haar measure.

`OrdinarySeparationStatement` specializes the Fourier coefficient of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1205–1206. The test on the norm-one subgroup is the
restriction of the original test. For **every** label $j$ in the image
of the specified set of Hecke pairs it gives `DiscreteTermSeparation`
with the identity twist. Thus the coefficient at zero is the trace of
the canonical right action integrated against that test and compressed
to `levelSelectedParts` at $j$, plus `ProperFamily.orbitSum` for $j$.
Each proper compression is trace class. The Weyl coefficient in the
proper sum is the grouped form of the weight of Arthur, *The Endoscopic
Classification of Representations*, §3.1, (3.1.1), p. 124. For a Levi
$M$ it is the orbit size times
$$
  \frac{|W_0^M|}{|W_0^G|}\,|\det(u-1)_{\mathfrak a_M/\mathfrak a_G}|^{-1}.
$$
The regular-class operator uses transfer followed by the standard return
map, in the convention of X.5.1. The weight comparison alone does not
prove a change of parabolic convention for these operators.

The radius is `infinitesimalRadius` for the supplied archimedean Cartan
frame. At every real $b$, the subseries of coefficients with imaginary
radius $b$ converges absolutely and sums to `atRadius`. All coefficients
use the same ambient family of proper operators, built with a
distinguished label in the image. The selection in `piDisc` is made
anew at the label being evaluated.

This comparison assumes the slice, separation, radius, proper inversion
and rational Weyl count statements, the proper induction data with its
input results, the level match, restricted tensors and counted elliptic
rows for the family. It applies to any nonempty set of pairs for which
these hypotheses hold. Exhaustion of the spectral labels and existence
of counted bases are separate questions.
