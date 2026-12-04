# Bounded norm images of a torus under a coprime extension

For a commutative affine group scheme \(T\) over a field \(k\), a finite
Galois extension \(L/k\) and a valuation \(v_L\) of \(L\) (in
multiplicative notation), the Library's `torusNormIwahori k L vL T` is the
image under the norm \(T(L)\to T(k)\) (`rationalNorm`) of the bounded
points of \(T(L)\) (`characterValuationKernel`: the points at which every
character of \(T\) defined over \(L\) has valuation \(1\)). The
valuation is an arbitrary parameter; for example, for the trivial
valuation every point is bounded.

In Kaletha–Prasad §2.5(c)–(d) the ground field \(F\) (their \(k\)) is a
discretely valued Henselian field with perfect residue field, and
\(F^{\mathrm{ur}}\) (their \(K\), not the field \(K\) of the statement
below) is the maximal unramified extension of \(F\) in a fixed separable
closure. When the base field of `torusNormIwahori` is \(F^{\mathrm{ur}}\),
the extension \(L/F^{\mathrm{ur}}\) is finite Galois and splits the torus
\(T\), and \(v_L\) is the prolongation to \(L\) of the prescribed
valuation, the bounded points are the group \(T(L)^b\) of their
Proposition 2.5.8 and `torusNormIwahori` is the Iwahori subgroup
\(T(F^{\mathrm{ur}})_0\) of their Definition 2.5.13; the Iwahori subgroup
of \(T(F)\) is the intersection \(T(F)_0=T(F^{\mathrm{ur}})_0\cap T(F)\).
The module shows that the bounded norm image is compatible with a finite
Galois extension of the base field whose degree is coprime to the degree
of the splitting extension.

## Main statement

`CoprimeTorusNormComparisonStatement` (universe parameters `u`, `v`,
proved by `coprimeTorusNormComparisonStatement`) assumes:

- fields with towers \(k\to K\to M\) and \(k\to L\to M\), such that
  the five extensions \(K/k\), \(L/k\), \(M/k\), \(M/K\) and \(M/L\)
  are finite Galois;
- \([K:k]\) and \([L:k]\) coprime, and the restriction
  \(\operatorname{Gal}(M/K)\to\operatorname{Gal}(L/k)\),
  \(\sigma\mapsto\sigma|_L\), bijective;
- an affine commutative group scheme \(T\) over \(k\);
- valuations \(v_L\), \(v_M\) of \(L\), \(M\) with values in the same
  linearly ordered commutative group with zero, such that \(v_L\) is
  equivalent to the restriction of \(v_M\) to \(L\)
  (`vL.HasExtension vM`);
- the three invariance identities \(v_L(\sigma z)=v_L(z)\) for
  \(\sigma\in\operatorname{Gal}(L/k)\), and \(v_M(\sigma z)=v_M(z)\) for
  \(\sigma\in\operatorname{Gal}(M/K)\) and for
  \(\sigma\in\operatorname{Gal}(M/L)\).

It concludes that the preimage under \(T(k)\to T(K)\) of
`torusNormIwahori K M vM T_K` is `torusNormIwahori k L vL T`, where
\(T_K\) is the base change of \(T\) to \(K\). In words: a point of
\(T(k)\) is a norm of a bounded point of \(T(L)\) if and only if its
image in \(T(K)\) is a norm of a bounded point of \(T(M)\).

The theorem `coprimeTorusNormComparison` is the same result with the
hypotheses as arguments. The module also proves:

- `restrictNormal_bijective_of_coprime`: if \(K\) and \(L\) are finite
  Galois subextensions of \(\Omega/k\) with coprime degrees and
  \(M=K\sqcup L\) is their compositum, then the restriction
  \(\operatorname{Gal}(M/K)\to\operatorname{Gal}(L/k)\) is bijective;
- `rationalNorm_restrictNormal_square`: when this restriction is
  bijective, the norm from \(T(M)\) to \(T(K)\) of the image of a point
  of \(T(L)\) is the image in \(T(K)\) of its norm to \(T(k)\).

## Proof

For the compositum, an automorphism of \(M\) over \(K\) is determined by
its restrictions to \(K\) (trivial) and to \(L\), so restriction to \(L\)
is injective. Coprimality gives linear disjointness of \(K\) and \(L\)
(`IntermediateField.LinearDisjoint.of_finrank_coprime`), hence
\([M:K]=[L:k]\) and the two Galois groups have the same order.

The norm of a point is the product of its Galois conjugates. Reindexing
this product along the bijection
\(\operatorname{Gal}(M/K)\to\operatorname{Gal}(L/k)\) gives
`rationalNorm_restrictNormal_square`.

Inclusion \(\supseteq\): let \(t\) be the norm of a bounded point
\(y\in T(L)\). The image of \(y\) in \(T(M)\) is bounded for \(v_M\)
(`characterValuationKernel_le_comap`, using \(\operatorname{Gal}(M/L)\)
invariance), and the comparison \(T_L\) base changed to \(M\) \(\cong\)
\(T_M\) \(\cong\) \(T_K\) base changed to \(M\) (`towerBaseChangeIso`)
preserves boundedness. The norm to \(T(K)\) of the resulting point is
the relative norm of the image of \(y\)
(`relativeRationalNorm_towerBaseChangeIso`), which by the square formula
is the image of \(t\) in \(T(K)\).

Inclusion \(\subseteq\): let the image of \(t\in T(k)\) in \(T(K)\) be
the norm of a bounded point \(y\) of \(T(M)\). The norm from \(T(K)\) to
\(T(k)\) of the image of \(t\) is \(t^{[K:k]}\); computing the norm from
\(T(M)\) to \(T(k)\) through \(L\) instead shows that \(t^{[K:k]}\) is the
norm of a bounded point of \(T(L)\) (the relative norm
`relativeBoundedRationalNorm` keeps bounded points bounded). The point
\(t\) is bounded for the restriction of \(v_M\) to \(k\), since its image
in \(T(K)\) is a norm of a bounded point
(`torusNormIwahori_le_characterValuationKernel`). Hence its image in
\(T(L)\) is bounded and its norm \(t^{[L:k]}\) lies in the lower norm
image. A Bézout identity \(a[K:k]+b[L:k]=1\) then puts \(t\) in
`torusNormIwahori k L vL T`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), in the
notation \(F\), \(F^{\mathrm{ur}}\) above: the maximal bounded subgroup
\(T(F)^b\) of a torus as the points at which all characters have
additive valuation zero (valuation \(1\) in multiplicative notation),
Proposition 2.5.8, printed p. 88 (PDF p. 119); the norm image in
\(T(F^{\mathrm{ur}})\) of the bounded points of \(T(L)\) for a finite
Galois extension \(L/F^{\mathrm{ur}}\) splitting \(T\), and its
independence of \(L\), Lemma 2.5.12, printed p. 89 (PDF p. 120); the
Iwahori subgroup \(T(F^{\mathrm{ur}})_0\) defined as this image and
\(T(F)_0=T(F^{\mathrm{ur}})_0\cap T(F)\), Definition 2.5.13, printed
p. 90 (PDF p. 121). The
compatibility with a coprime-degree extension proved here is not stated
in the book; it is derived from these definitions, transitivity of
norms in towers and the degree of the compositum. Registered text:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
