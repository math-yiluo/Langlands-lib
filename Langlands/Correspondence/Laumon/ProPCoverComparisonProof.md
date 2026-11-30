# The Artin–Schreier comparison of covers with `p`-group monodromy

`artinSchreierCoverComparison` proves `ArtinSchreierCoverComparisonStatement` of
`Langlands.Correspondence.Laumon.ProPCoverComparison` at every universe `u` of the rings and
schemes. This is Katz (1986), Proposition (1.4.2), p. 79: for a prime `p` and a ring `R` with
`(p : R) = 0` and connected spectrum,

- `Spec R[T]` and `Spec R((T⁻¹))` are connected;
- for every geometric point `x` of `Spec R((T⁻¹))`, the map of maximal pro-`p` quotients of
  fundamental groups induced by `pullbackPathHom f x`, where
  `f = Spec (artinSchreierLaurentHom R) : Spec R((T⁻¹)) → Spec R[T]`, is bijective;
- pullback along `f` is fully faithful on finite étale covers with `p`-group monodromy,
  preserves `p`-group monodromy, and every finite étale cover of `Spec R((T⁻¹))` with
  `p`-group monodromy is isomorphic to the pullback of one of `Spec R[T]`.

## Proof

The theorem applies `artinSchreierCoverComparison_of_comparisons`, the proof of
`ArtinSchreierCoverComparisonReduction` in
`Langlands.Correspondence.Laumon.ProPCoverComparisonReduction`, to four theorems:

1. `affineEtaleFundamentalGroupCohomology : AffineEtaleFundamentalGroupCohomologyStatement.{u}`
   (`Langlands.Correspondence.Laumon.AffineEtaleFundamentalGroupCohomologyProof`), the
   `𝔽_p`-cohomology of connected affine schemes, Katz Lemma (1.4.3);
2. `freeProPComparison : FreeProPComparisonStatement.{u + 1}`
   (`Langlands.Correspondence.Laumon.FreeProPComparisonProof`), the comparison of free pro-`p`
   groups, Katz (2.3.7)–(2.3.8). It is used at universe `u + 1`, where the fundamental groups
   `Aut (fiber x)` of `u`-schemes live;
3. `affineArtinSchreierCohomology : AffineArtinSchreierCohomologyStatement.{u}`
   (`Langlands.Correspondence.Laumon.ArtinSchreierComparisonProof`), the Artin–Schreier
   description of `H¹(Spec B, ℤ/p)`, Katz (1.4.5);
4. `artinSchreierLaurentPolynomial : ArtinSchreierLaurentPolynomialStatement.{u}`
   (`Langlands.Correspondence.Laumon.ArtinSchreierLaurentPolynomialProof`), the bijection of
   the Artin–Schreier quotients of `R[T]` and `R((T⁻¹))`, Katz (1.4.5).

The reduction follows Katz (1.4.4)–(1.4.5), pp. 79–80. Connectedness is proved directly from
the idempotents of the two rings. By the first theorem the degree-two `𝔽_p`-cohomology of both
fundamental groups vanishes, so by the second their maximal pro-`p` quotients are free pro-`p`
groups. By the third and fourth theorems the pullback on `H¹(-, ℤ/p)` along `f` is bijective,
that is, precomposition with `pullbackPathHom f x` is a bijection of continuous
`𝔽_p`-characters. The criterion for maps of free pro-`p` groups then gives the bijection of
maximal pro-`p` quotients. The statements on covers follow from it by the Galois theory of
fibre functors, since the monodromy action on a cover with `p`-group monodromy factors through
the maximal pro-`p` quotient.

## Source

Katz, *Local-to-global extensions of representations of fundamental groups*, Ann. Inst.
Fourier (Grenoble) 36 (1986), no. 4, 69–106: Proposition (1.4.2), Lemma (1.4.3) and
(1.4.4)–(1.4.6), pp. 79–81, with the review of free pro-`p` groups in (2.3.4)–(2.3.8),
pp. 95–97.
