# Products on a cuspidal line, mirrored: the descending socle in \(\rho\nu^{s+s_0}\times L(\rho\nu^s,\rho\nu^{s-s_0})\)

The mirror image of module `KPSingletonLineProducts`.

Throughout, \(\rho\) is an irreducible quasicuspidal genuine representation of rank \(d\) of the
Kazhdan–Patterson cover whose central character has norm \(|\det|^{-s}\), \(s_0>0\) is a reducibility
point of \(\rho\) (some product of \(\rho\) and \(\rho\nu^{s_0}\) is reducible), and \(\rho\nu^x\)
denotes the twist `kpLineTwist x ρ`. Write \(c=\rho\nu^{s+s_0}\), \(b=\rho\nu^{s}\) and
\(a=\rho\nu^{s-s_0}\); when \(b\) is unitarizable the line \((c,b,a)\) is centered.

## Results

- `exists_kpLine_descending_socle_left`: let \(x\) be irreducible of rank \(2d\) with uniform Jacquet
  module \(b\otimes a\), and let \(I_2\) be a product of \(c\) and \(x\). Then \(I_2\) has an
  irreducible, admissible, unitarizable subrepresentation \(\pi\) whose uniform Jacquet module is a
  metaplectic tensor product of the descending line \((c,b,a)\).
- `kpLine_unitary_pair_isIrreducible_left`: if \(b\) is unitarizable and \(\pi\) is irreducible,
  admissible and unitarizable of rank \(3d\) with uniform Jacquet module \(c\otimes b\otimes a\), then
  every product of \(\pi\) and \(b\) (transported to rank \(1\cdot d\)) is irreducible.

## Proofs

As in module `KPSingletonLineProducts`: `descendingLine_socle_of_tensor` provides the socle of the
induction of the centered line, and `kpPairProduct_isIrreducible_of_semisimple` applies to the
semisimple product, whose word \((c,b,a,b)\) is carried by a single shuffle of the shape \((3d,d)\).

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.6 and the proof of Lemma A.7.
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), Proposition 7.4.
