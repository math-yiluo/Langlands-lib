# Torus depth reflection along a ramified extension of coprime degree

Let \(L/F\) be a finite extension of non-archimedean local fields, with
\(L\) inside a separable closure \(\Omega=F^{\mathrm{sep}}\), and let
\(j:\Omega\cong\Omega'=L^{\mathrm{sep}}\) be an \(L\)-isomorphism. Write
\(K=F^{\mathrm{ur}}\subseteq\Omega\) and \(K'=L^{\mathrm{ur}}\subseteq\Omega'\)
for the maximal unramified extensions (`inertiaFixedField`), and assume
the given algebra map \(K\to K'\) is the one induced by \(j\)
(`inertiaFixedFieldMap F L j`). For a torus \(T\) over \(K\) write
\(T_{K'}\) for its base change to \(K'\).

The module compares two filtrations of the torus over \(K\) and over
\(K'\) along the map of points \(T(K)\to T(K')\) (`rationalExtend`):

- the depth-zero subgroup `localTorusFiltration F T hT 0`, which is the
  Iwahori subgroup \(T(K)_0\) of Kaletha–Prasad Definition 2.5.13: the
  image under the norm of the bounded points of \(T(E)\) for a finite
  Galois splitting field \(E\) (`localTorusFiltration_zero`,
  `torusNormIwahori`);
- for weakly induced tori and \(r>0\), the minimal congruent filtration
  `minimalCongruentPoints F T hT r`, which then agrees with the standard
  filtration of Kaletha–Prasad Definition B.5.1
  (`minimalCongruentPoints_eq_localTorusFiltration_of_factorization`).

## Main statement

`RamifiedTorusPointReflectionStatement` (universe parameter `u`, proved
by `ramifiedTorusPointReflection`) assumes, in the setting above:

- \(K'/K\) is finite Galois;
- \(T\) is a torus over \(K\) whose base change \(T_{K'}\) is a torus,
  and the underlying schemes of \(T\) and \(T_{K'}\) are affine;
- \(E\subseteq\Omega\) is a finite Galois extension of \(K\) splitting
  \(T\);
- the degrees \([K':K]\) and \([E:K]\) are coprime.

It concludes two things.

1. A point of \(T(K)\) lies in the depth-zero subgroup of \(T\) if and
   only if its image in \(T(K')\) lies in the depth-zero subgroup of
   \(T_{K'}\).
2. If moreover \(T\) and \(T_{K'}\) are weakly induced
   (`IsWeaklyInducedTorus`), \(e>0\) is the ramification index of \(L/F\)
   (`IsRamificationIndex F L e`) and \(r>0\), then a point of \(T(K)\)
   lies in `minimalCongruentPoints F T hT r` if and only if its image in
   \(T(K')\) lies in the minimal congruent filtration subgroup of
   \(T_{K'}\) at depth \(e\cdot r\).

The two clauses are also stated with the hypotheses as arguments, inside
the namespace `MaximalUnramified`:
`comap_localTorusFiltration_zero_of_coprime` and
`comap_minimalCongruentPoints_mulDepth_of_coprime`.

## Other results

The module also proves the following.

- For fields \(k\), \(K\), embedded in \(\Omega_1\) and \(\Omega_2\)
  respectively, and a ring isomorphism \(j:\Omega_1\cong\Omega_2\)
  compatible with the embeddings of \(k\): `transportedBase j hj` is the
  image of \(K\) in \(\Omega_1\) under \(j^{-1}\), isomorphic to \(K\)
  over \(k\) (`transportedBaseEquiv`). For a field \(E\) between \(k\)
  and \(\Omega_1\), `transportedCompositum j hj E` is the image under
  \(j\) of the compositum of \(E\) with `transportedBase j hj`, a field
  between \(K\) and \(\Omega_2\) and isomorphic over \(k\) to that
  compositum (`transportedCompositumEquiv`). It is a \(k\)-algebra
  through \(K\) and an \(E\)-algebra through \(j\). If \(K/k\) and
  \(E/k\) are finite Galois, then so are the extensions of
  `transportedCompositum j hj E` over \(k\), \(K\) and \(E\) (instances).
- `transportedCompositum_restrictNormal_bijective`: if moreover
  \([K:k]\) and \([E:k]\) are coprime, then restriction from the
  automorphisms of `transportedCompositum j hj E` over \(K\) to
  \(\operatorname{Gal}(E/k)\) is bijective.
- `isSplitTorus_baseChange_of_square`: if \(E\) splits a torus \(T\) over
  \(k\) and a field \(M\) contains both \(K\) and \(E\) compatibly over
  \(k\), then \(M\) splits the base change of \(T\) to \(K\).
- `coprimeTorusNormComparison_of_invariant`: the coprime norm comparison
  `coprimeTorusNormComparison` for real valuations, with the two
  invariance hypotheses on the valuation of \(M\) replaced by invariance
  under \(\operatorname{Gal}(M/k)\).
- `valuation_invariant_of_isEquiv`: for a finite Galois extension
  \(M/K\) and a real valuation \(w\) of \(M\) whose restriction to \(K\)
  is equivalent to a nontrivial valuation \(v\) with Henselian valuation
  ring, \(w\) is invariant under \(\operatorname{Gal}(M/K)\).
- In the namespace `MaximalUnramified`: `sepClosureEquiv_algebraMap` (the
  isomorphism \(j\) carries the inclusion \(K\subseteq\Omega\) to the
  composite \(K\to K'\subseteq\Omega'\)); and, for
  \(M=\) `transportedCompositum j.toRingEquiv _ E`, the field generated
  over \(K'\) by \(j(E)\):
  `transportedCompositum_isSplitTorus` (\(M\) splits \(T_{K'}\)),
  `transportedCompositum_hasExtension` (the valuation of \(M\) restricted
  from \(\Omega'\) extends that of \(E\) along \(j\)),
  `transportedCompositum_valuation_isEquiv` (its restriction to \(K\) is
  equivalent to the valuation of \(K\)) and
  `transportedCompositum_valuation_invariant` (it is invariant under the
  automorphisms of \(M\) over \(K\)).

## Proof

Depth zero. Let \(M\subseteq\Omega'\) be the field generated over \(K'\)
by \(j(E)\). It is the image under \(j\) of the compositum of \(E\) with
\(j^{-1}(K')\), and \(M\) splits \(T_{K'}\). By
`localTorusFiltration_zero` the two depth-zero subgroups are
`torusNormIwahori K E` and `torusNormIwahori K' M`, for the valuations
of \(E\) and \(M\) restricted from \(\Omega\) and \(\Omega'\). These
valuations are compatible along \(j\) (`sepClosureValuation_le_iff`), so
the valuation of \(E\) extends to that of \(M\). The extension
\(j^{-1}(K')/K\) is isomorphic to \(K'/K\), so its degree is coprime to
\([E:K]\). Hence restriction
\(\operatorname{Aut}_{K'}(M)\to\operatorname{Gal}(E/K)\) is bijective:
it is conjugate under \(j\) to the restriction map of the compositum,
which is bijective by `restrictNormal_bijective_of_coprime`. The
valuation of \(E\) is Galois invariant
(`intermediateValuation_conjugate`). The valuation of \(M\) restricts on
\(K\) to a valuation equivalent to the valuation of \(K\), which is
nontrivial with Henselian valuation ring
(`Kottwitz.fixedFieldValuation_isNontrivial`,
`Kottwitz.fixedFieldValuation_valuationSubring_isHenselian`). So it is
invariant under \(\operatorname{Gal}(M/K)\)
(`Langlands.FieldTheory.realValuation_invariant_of_finiteGalois`), and in
particular under the automorphisms of \(M\) over \(K'\) and over \(E\).
`coprimeTorusNormComparison` then gives the first clause.

Positive depth. For weakly induced tori and \(r>0\), both minimal
congruent filtrations equal standard filtrations
(`minimalCongruentPoints_eq_localTorusFiltration_of_factorization`, with
the factorizations from `nonemptyWeaklyInducedFactorization`). The
standard filtrations at depths \(r\) and \(e\cdot r\) correspond under
\(T(K)\to T(K')\) once they correspond at depth zero
(`MaximalUnramified.comap_localTorusFiltration_mulDepth`), and the depth
zero case is the first clause.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): the Iwahori
subgroup \(T(F^{\mathrm{ur}})_0\) of a torus as the norm image of the
bounded points over a finite Galois splitting extension, Lemma 2.5.12 and
Definition 2.5.13, printed pp. 89–90 (PDF pp. 120–121); the standard
filtration, Definition B.5.1, printed p. 667 (PDF p. 698); the minimal
congruent filtration, §B.10. The comparison along a ramified extension
\(L^{\mathrm{ur}}/F^{\mathrm{ur}}\) of degree coprime to the splitting
degree is not stated in the book. It is derived here from these
definitions, the coprime norm comparison of `coprimeTorusNormComparison`
and the depth rescaling by the ramification index of
`MaximalUnramified.comap_localTorusFiltration_mulDepth`. Registered text:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
