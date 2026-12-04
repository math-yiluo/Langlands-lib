# Unimodularity from an adjoint-invariant trace density

`exists_normalizedInvariantHaar` proves `NormalizedInvariantHaarStatement`.
Let \(G\) be a closed subgroup of the units of a finite-dimensional real
normed algebra, with exponential Lie algebra \(\mathfrak g\) of dimension
\(d\). Let \(B\) be a nondegenerate real bilinear form on \(\mathfrak g\)
that is invariant under the adjoint action of every element of \(G\).
Then \(G\) has a left and right invariant Haar measure \(\mu\) with
exponential density one relative to \(B\).

## The normalization

`HasExponentialDensity μ B 1` is the following condition. For every real
basis \(b\) of \(\mathfrak g\), consider the exponential image of the box
\(\{\sum_i x_i b_i : |x_i|<\varepsilon\}\). Its \(\mu\)-mass divided by
\((2\varepsilon)^d\) tends, as \(\varepsilon\to0^+\), to
\[
 \sqrt{\bigl|\det\bigl(B(b_i,b_j)\bigr)_{i,j}\bigr|}.
\]
The Gram determinants of two bases differ by the square of the determinant
of the change of basis. So a single measure satisfies this limit in every
basis as soon as it does in one. In an orthonormal basis for a definite
form the limit is one. The measure \(\mu\) is the Haar measure whose
infinitesimal volume element at the identity is the volume element of
\(B\), transported by the exponential.

## The proof

`exists_normalizedExponentialHaar` (in the module
`NormalizedExponentialDensity`) supplies a left Haar measure \(\eta\) with
this density for every nondegenerate \(B\). It uses neither invariance of
\(B\) nor unimodularity.

Conjugation on the finite-dimensional ambient algebra commutes with
the exponential. It therefore restricts to a real linear
equivalence of the Lie algebra defined by the subgroup, and
conjugates an exponential box to the box in the conjugated basis.

If a nondegenerate bilinear form is invariant under that action,
the original basis and its conjugate have the same Gram matrix.
Consequently their Haar density limits coincide and are positive.
Haar uniqueness also relates the masses of their boxes by one
constant, the Haar character of the conjugating automorphism.
The coincident limits force this constant to be one. Right
translation is the composition of a conjugation and a left
translation, so the measure is right invariant.

## Application to centralizer volumes

This normalization is derived for the elliptic orbital formula of
R. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), Lemma 3.1, printed p. 659
(PDF p. 7). For a semisimple elliptic element the lemma expresses the
stable orbital integral of the real test function as the coefficient
trace times \(e(I)\), divided by the volume of
\(A_G(\mathbb R)^0\backslash I(\mathbb R)\). Here \(I\) is the inner form
of the centralizer that is anisotropic modulo \(A_G\). The formula needs
compatible Haar measures on the real centralizer and on \(I\).
[Original article](https://doi.org/10.1007/BF02100620)

The Harris real test function statement in
`Langlands.Shimura.PEL.HarrisKottwitzRealTests` prescribes these measures
through `HasTraceDensity`. It uses the real trace form
\(B(X,Y)=\sum_\tau\operatorname{Re}\operatorname{Tr}(X_\tau Y_\tau)\) on
the skew-adjoint centralizer Lie algebras, which is invariant under
conjugation. Suppose a centralizer is identified with a closed matrix
group as here, with its actual matrix exponential and Lie algebra, and
the trace form is nondegenerate on that Lie algebra. Then the result here
gives a two-sided Haar measure satisfying `HasTraceDensity` with
factor one. The trace pairing on corresponding complexified blocks is
preserved by the inner identification of the centralizer with \(I\). The
two measures built from it are therefore compatible. The volume in
Lemma 3.1 is then the total mass of the compact quotient for the
Gram-normalized measure on \(I(\mathbb R)\). This file proves the general
existence result. It does not identify the Harris centralizers or compute
those volumes.
