# Statements: `H¹_ab` and the isomorphism for connected reductive groups

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §3.4 (printed p. 577),
§4.2 (p. 580, Step 3) and Theorem 4.11 (p. 589). Definitions are in
`Langlands.Endoscopy.Rigid.Abelianized`. This file states the results and does not prove them.

- `AbelianizedBijectiveStatement` (§3.4): `H¹(u → W, Z → G) → H¹_ab(u → W, Z → G)` is a bijection
  when `F` is a nonarchimedean local field of characteristic `0` (by Kneser's theorem every inner
  form of `G_sc` has trivial `H¹`, so the relation only identifies cohomologous cocycles), and when
  `G` is a torus (then `G_sc` is trivial). It holds for every extension `W`.
- `ReductiveIsomorphismUniquenessStatement` (§4.2, Step 3): given the torus family of
  Theorem 4.8, a reductive family with the properties of `IsKalethaReductiveFamily` is unique;
  the source deduces this from Corollary 3.7 (the classes come from a fundamental maximal torus).
- `ReductiveIsomorphismExistenceStatement` (Theorem 4.11): such a family exists. The source builds
  it on a fundamental maximal torus `S`: `Ȳ_{+,tor}(Z → S) → H¹(u → W, Z → G)` is surjective
  (Corollary 3.7), its fibres in `H¹_ab` are torsors under the image of `X_*(S_sc)_{Γ,tor}`
  (Lemma 4.9), the quotient is identified with Kaletha's colimit for `S` (display (4.9)), and the
  maps for two fundamental tori agree by Lemmas 4.2 and 4.10.
