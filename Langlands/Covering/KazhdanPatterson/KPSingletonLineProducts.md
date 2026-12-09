# Products on a cuspidal line: the descending socle and its unitary product with \(\rho\nu^s\)

Throughout, \(\rho\) is an irreducible quasicuspidal genuine representation of rank \(d\) of the
Kazhdan–Patterson cover whose central character has norm \(|\det|^{-s}\), \(s_0>0\) is a reducibility
point of \(\rho\) (some product of \(\rho\) and \(\rho\nu^{s_0}\) is reducible), and \(\rho\nu^x\)
denotes the twist `kpLineTwist x ρ`. Write \(c=\rho\nu^{s+s_0}\), \(b=\rho\nu^{s}\) and
\(a=\rho\nu^{s-s_0}\); when \(b\) is unitarizable the line \((c,b,a)\) is centered.

## Results

- `IsGenuineMetaplecticTensorProduct.congr_family_kp`: a metaplectic tensor product of a family is
  one of every equal family.
- `exists_kpLine_scalar_injective`: the lifted \(n\)-th power of a uniformizer acts on the twists
  \(\rho\nu^x\) by scalars that are pairwise distinct for distinct real \(x\); these scalars separate
  the letters of the line in Jacquet words.
- `rankCastRep_prop`: a property of representations of rank \(d\) transports along an equality of
  ranks.
- `exists_kpLine_descending_socle`: let \(y\) be irreducible of rank \(2d\) with uniform Jacquet
  module \(c\otimes b\), and let \(I_2\) be a product of \(y\) and \(a\). Then \(I_2\) has an irreducible,
  admissible, unitarizable subrepresentation \(\pi\) whose uniform Jacquet module is a metaplectic
  tensor product of the descending line \((c,b,a)\).
- `kpLine_unitary_pair_isIrreducible`: if \(b\) is unitarizable and \(\pi\) is irreducible, admissible
  and unitarizable of rank \(3d\) with uniform Jacquet module \(c\otimes b\otimes a\), then every
  product of \(b\) (transported to rank \(1\cdot d\)) and \(\pi\) is irreducible.

## Proofs

For `exists_kpLine_descending_socle`: by `kpPairProduct_words`, \(I_2\) embeds in the induction of a
metaplectic tensor product of \((c,b,a)\); the exponents \(s+s_0,s,s-s_0\) have mean \(s\), so
`descendingLine_socle_of_tensor` (module `KPDescendingLineSocle`) gives the irreducible unitarizable
socle \(\pi\) of that induction, and an irreducible subrepresentation of \(I_2\) is isomorphic to it.

For `kpLine_unitary_pair_isIrreducible`: the product is admissible and unitarizable, hence
semisimple (`IsKPInducedProduct.isSemisimpleRepresentation`), and the word
\((b,c,b,a)\) is carried by a single shuffle of the shape \((d,3d)\) because the scalars of
\(a,b,c\) are distinct (`exists_kpLine_scalar_injective`); `kpPairProduct_isIrreducible_of_semisimple`
concludes.

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.6 and the proof of Lemma A.7.
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), Proposition 7.4.
