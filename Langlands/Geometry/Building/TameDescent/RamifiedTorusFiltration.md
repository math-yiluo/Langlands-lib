# Geometric torus depth under ramified scalar extension

Let \(F\) be a non-archimedean local field, \(L\subseteq F^{\mathrm{sep}}\) a
finite extension carrying a compatible local-field structure, and \(e\) its
ramification index (`IsRamificationIndex F L e`, so normalized orders of
elements of \(F\) are multiplied by \(e\) in \(L\)). Write \(K\) and \(K'\)
for the maximal unramified extensions of \(F\) and \(L\) inside their
separable closures (`inertiaFixedField`), and fix an isomorphism
\(j\colon F^{\mathrm{sep}}\to L^{\mathrm{sep}}\) over \(L\). The module
compares torus filtrations over \(K\) and \(K'\) along the induced field
map `inertiaFixedFieldMap F L j`. In the statements the map \(K\to K'\) is an
arbitrary algebra structure together with a hypothesis `hj` saying that its
`algebraMap` is `inertiaFixedFieldMap F L j`.

## Main statement

`RamifiedGeometricTorusDepthStatement` says: for every torus \(T\) over
\(K\) with affine underlying scheme, every \(e>0\) as above and every real
\(r>0\), the preimage under \(T(K)\to T(K')\) of the geometric character
congruence subgroup `localGeometricCharacterCongruence L` of the base change
\(T_{K'}\) at depth \(er\) is the geometric character congruence subgroup
`localGeometricCharacterCongruence F T r`. The theorem
`ramifiedGeometricTorusDepth` proves it by applying
`MaximalUnramified.comap_localGeometricCharacterCongruence_mulDepth`.

The geometric character congruence at depth \(r>0\) consists of the points
\(t\in T(K)\) with \(v(\chi(t)-1)\ge r\) for every character \(\chi\) of
\(T\) over \(F^{\mathrm{sep}}\). Here \(v\) is the additive valuation of
\(F^{\mathrm{sep}}\) normalized by the order of \(F\); on the \(L\) side
the valuation is normalized by the order of \(L\).

## Declarations and proofs

- `comap_extendedCharacterCongruence_of_splitSquare` is the field-theoretic
  core. Take fields \(k\to k'\), \(k\to\Omega\), \(k'\to\Omega'\) and a ring
  map \(\varphi\colon\Omega\to\Omega'\) making the square commute. Suppose
  \(\Omega\) splits the commutative group scheme \(T\) over \(k\), and
  additive valuations \(v\) on \(\Omega\) and \(w\) on \(\Omega'\) satisfy
  \(s\le w(\varphi a)\iff r\le v(a)\) for all \(a\in\Omega\), with
  \(r,s>0\). Then the preimage in \(T(k)\) of the \(s\)-congruence of
  \(T_{k'}\) tested over \(\Omega'\) is the \(r\)-congruence of \(T\) tested
  over \(\Omega\). The proof makes \(\Omega'\) an algebra over \(\Omega\) and
  \(k\) through \(\varphi\). The tower isomorphisms of base change
  (`rationalExtend_mem_characterCongruence_of_tower` and its converse) pass
  between the iterated base changes \(k\to k'\to\Omega'\) and
  \(k\to\Omega\to\Omega'\). Over the split field \(\Omega\) every character
  of \(T_{\Omega'}\) is the base change of a character of \(T_\Omega\). Its
  value at an extended point is the image of the original value, so the
  valuation hypothesis compares the two congruence conditions (private
  lemma `mem_characterCongruence_extend_of_split`).
- `MaximalUnramified.comap_localGeometricCharacterCongruence_mulDepth`
  applies this with \(k=K\), \(k'=K'\), \(\varphi=j\), \(s=er\) and the
  splitting field of `localTorusSplittingData`, base changed to
  \(F^{\mathrm{sep}}\). The valuation hypothesis is
  `sepClosure_addValuation_depth_iff` from `MaximalUnramifiedOrder`. The
  square commutes by `hj` and `inertiaFixedFieldMap_coe`.
- `MaximalUnramified.comap_localTorusFiltration_mulDepth` gives the same
  comparison for the standard torus filtration `localTorusFiltration`
  (KP Definition B.5.1), assuming the comparison at depth \(0\) as the hypothesis `h₀`.
  At positive depth the standard filtration is the intersection of the
  depth-zero subgroup with the geometric character congruence
  (`localTorusFiltration_eq_of_splitting`,
  `localTorusFiltrationAtSplitting`). Preimages commute with intersections,
  so the result follows from `h₀` and the previous theorem.
- `minimalCongruentPoints_eq_localTorusFiltration_of_factorization` says
  that for a torus \(T\) over \(K\) with a `WeaklyInducedFactorization` and
  \(r>0\), the minimal congruent filtration `minimalCongruentPoints` at
  \(r\) equals the standard filtration at \(r\). A
  `WeaklyInducedFactorization` consists of an induced torus \(S\), maps
  \(T\to S\to T\) and a degree \(d\) prime to the residue characteristic,
  with composite multiplication by \(d\). The inclusion
  `minimalCongruentPoints_le_localTorusFiltration` is in the Library. For
  the converse, take \(t\) in the standard filtration at \(r\); it lies in
  the minimal congruent subgroup of depth \(0+\). Its image in \(S(K)\) lies in
  the standard filtration of \(S\), which equals the minimal congruent one
  for induced tori
  (`minimalCongruentPoints_eq_localTorusFiltration_of_induced`).
  Functoriality of the minimal congruent filtration
  (`minimalCongruentFunctoriality`) maps it back to \(t^d\). Then
  `minimalCongruentPoints_mem_of_coprime_pow` removes the prime-to-\(p\)
  power.
- `MaximalUnramified.WeaklyInducedFactorization.baseChange_of_common_splitting`
  base changes such a factorization along \(K\to K'\). It needs a finite
  Galois \(E/K\) splitting the induced torus and a finite Galois \(M/K'\)
  that is also an \(E\)-algebra, compatibly with \(K\). The base-changed
  torus is induced by `IsInducedTorus.baseChange_of_common_splitting`. The
  degree is kept; it stays prime to the residue characteristic because the
  residue fields of \(K\) and \(K'\) have the same characteristic
  (`inertiaFixedFieldMap_residueChar`). The composite identity is base
  changed with `TorusSurjectionIsogenySection.baseChange_map_zsmul_id`.

## Source

The standard filtration is Definition B.5.1 of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), printed p. 667 (PDF p. 698):
\(T(k)^{\mathrm{std}}_r\) consists of the points of \(T(k)_0\) with
\(\omega(\chi(t)-1)\ge r\) for all absolute characters \(\chi\), where
\(\omega\) is normalized on \(k\). The remark after that definition
compares it with the unramified extension, where the normalization does not
change. The ramified comparison here is derived: the normalization of the
valuation changes by the ramification index (Serre, *Local Fields*, Ch. I
§4). The factorization argument is that of Proposition B.6.6 and Corollary
B.10.13 of Kaletha–Prasad (minimal congruent filtration, §B.10). Registered
texts: `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`;
`serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
