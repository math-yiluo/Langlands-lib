# The first-order torus character relation under ramified base change

Let \(F\) be a non-archimedean local field, \(L\subseteq F^{\mathrm{sep}}\) a
finite extension carrying a compatible local-field structure
(`ValuativeExtension F L`), and \(e>0\) its ramification index
(`IsRamificationIndex F L e`). Write \(K\) and \(K'\) for the maximal
unramified extensions of \(F\) and \(L\) inside their separable closures
(`inertiaFixedField`), \(O\) and \(O'\) for their valuation rings
(`fixedFieldIntegers`), and fix an isomorphism
\(j\colon F^{\mathrm{sep}}\to L^{\mathrm{sep}}\) over \(L\). The map
\(K\to K'\) is an arbitrary algebra structure together with a hypothesis
`hj` saying that its `algebraMap` is the map `inertiaFixedFieldMap F L j`
induced by \(j\). Write \(\nu_F\) for the additive valuation on
\(F^{\mathrm{sep}}\) normalized by \(F\) and \(\nu_L\) for the one on
\(L^{\mathrm{sep}}\) normalized by \(L\)
(`algebraicExtensionAddValuation`).

## Main statement

For a commutative group scheme \(T\) over \(K\) with affine structure
morphism, a point \(g\in T(K)\), a tangent vector \(X\in\operatorname{Lie}(T)\)
(`GenericLie O T.toGrp`) and a depth \(s\ge 0\), the Library's
`TorusMoyPrasadCharacterRelation F T s g X` (module
`TorusFiltration/GeometricTorusDifference`) says that
\[
\nu_F\bigl(\chi(g)-1-d\chi(X)\bigr)\ \ge\ s
\]
for every character \(\chi\) of \(T_{F^{\mathrm{sep}}}\), where \(g\) and
\(X\) are extended to \(F^{\mathrm{sep}}\) by `torusGeometricPoint` and
`torusGeometricTangent`, and \(d\chi(X)\) is the coefficient of
\(\varepsilon\) in the value of \(\chi\) at the extended dual-number point.

`RamifiedTorusCharacterRelationStatement` says: for every torus \(T\) over
\(K\) with affine structure morphism, every \(e>0\) as above, every
\(s\ge 0\), every \(g\in T(K)\) and every \(X\in\operatorname{Lie}(T)\), if
the relation holds for \((g,X)\) at depth \(s\), then it holds over \(L\) at
depth \(e\cdot s\) for the base change \(T_{K'}\), the extended point
`rationalExtend K K' T.toGrp g` and the extended tangent vector
`GenericLie.baseChangeMap O O' K' T.toGrp X` (the dual-number point pushed
along \(K[\varepsilon]\to K'[\varepsilon]\)). The theorem
`ramifiedTorusCharacterRelation` proves it by
`MaximalUnramified.torusMoyPrasadCharacterRelation_ramified`.

## Declarations and proofs

- `GroupScheme.GaloisPointComparison.exists_characterValue_eq_of_fieldSquare`
  is the field-theoretic core. Take fields \(k\to K\to M\) and
  \(k\to\Omega\), a ring map \(\varphi\colon\Omega\to M\) such that
  the two composites \(k\to M\) agree (hypothesis `hφ`), and a
  commutative group scheme \(S\) over \(k\) whose base change to \(\Omega\)
  is a split torus. For every character \(\chi\) of the iterated base change
  \((S_K)_M\) it gives a character \(\chi'\) of \(S_\Omega\) such that:
  if an \(M\)-point \(s\) of \((S_K)_M\) and an \(\Omega\)-point \(t\) of
  \(S_\Omega\) have the same image in \(S\) (after \(\operatorname{Spec}
  \varphi\)), then \(\chi(s)=\varphi(\chi'(t))\); and if a point \(s\) over
  \(M[\varepsilon]\) and a point \(t\) over \(\Omega[\varepsilon]\) have the
  same image in \(S\), then the \(\varepsilon\)-coefficients satisfy
  \(\chi(s)_\varepsilon=\varphi(\chi'(t)_\varepsilon)\).

  Proof. Make \(M\) an \(\Omega\)-algebra through \(\varphi\) and a
  \(k\)-algebra through \(\Omega\). The tower isomorphisms
  `towerBaseChangeIso` (private `commTowerIso`) identify \((S_K)_M\) and
  \((S_\Omega)_M\) with \(S_M\). Transport \(\chi\) to a character of
  \((S_\Omega)_M\); since \(S_\Omega\) is split, it is the base change of a
  character \(\chi'\) of \(S_\Omega\)
  (`IsSplitTorus.characterLattice_baseChange_bijective`). Points of the two
  iterated base changes with the same image in \(S\) have the same image in
  \(S_M\) (private `towerPoint_eq`, by injectivity of
  `Lie.affineBaseChangeEquiv` and `towerBaseChangeIso_hom_fst`), so
  `Lie.characterValue_comp` and `Lie.characterValue_baseChange` give
  \(\chi(s)=\chi'(t_M)\), where \(t_M\) is \(t\) pushed along
  \(\Omega\to M\) (resp. \(\Omega[\varepsilon]\to M[\varepsilon]\)).
  Finally `CocharacterDatum.characterValue_affineMap` moves the value along
  the coefficient change.
- `MaximalUnramified.torusMoyPrasadCharacterRelation_ramified` applies this
  with \(k=K\), \(K=K'\), \(\Omega=F^{\mathrm{sep}}\),
  \(M=L^{\mathrm{sep}}\), \(\varphi=j\) and \(S=T\). The torus splits over
  \(F^{\mathrm{sep}}\) because it splits over the field of
  `localTorusSplittingData` (private `torus_sepClosure_split`, by
  `IsSplitTorus.baseChange_fieldTower`). The square of fields commutes by
  `hj` and `inertiaFixedFieldMap_coe`. The extended point of
  `rationalExtend K K' T.toGrp g` over \(L^{\mathrm{sep}}\) and the
  extended point of \(g\) over \(F^{\mathrm{sep}}\) have the same image in
  \(T\) up to \(j\) (private `geometricPoint_fst`, from `rationalExtend_fst`
  and `rationalCoeffEquiv_left`); the same holds for the extended tangent
  points (private `geometricTangent_fst`, from
  `Lie.kernelFieldExtension_val_fst_eq` and
  `Lie.kernelBaseChangeLinearEquiv`). Hence for each character \(\chi\) of
  \((T_{K'})_{L^{\mathrm{sep}}}\) there is a character \(\chi'\) of
  \(T_{F^{\mathrm{sep}}}\) with
  \[
  \chi(g)-1-d\chi(X) \;=\; j\bigl(\chi'(g)-1-d\chi'(X)\bigr)
  \]
  (private `characterDifference_eq`), and
  `sepClosure_addValuation_depth_iff` (module `MaximalUnramifiedOrder`),
  \(e\,r\le\nu_L(j(x))\iff r\le\nu_F(x)\), turns depth \(s\) for
  \(\chi'\) into depth \(e\cdot s\) for \(\chi\) (private
  `characterDifference_depth`).

## Source

The relation is the split test of Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), Proposition B.6.9 and its proof, printed pp. 673–674
(PDF pp. 704–705): for a torus split over a larger field, a point with
coordinates \(1+x_i\) corresponds to the tangent vector with coordinates
\(x_i\), so \(\chi(g)-1\equiv d\chi(X)\) modulo depth \(s\) on every
character; its proof compares the isomorphism of an induced torus with
the one for the torus split over a larger field. The
comparison under a ramified extension is derived: the base change of a
character is again a character, and the normalized valuation of \(L\) is
\(e\) times that of \(F\) on \(F^{\mathrm{sep}}\) (Serre, *Local Fields*,
Ch. I §4), so depth \(s\) below becomes depth \(e\cdot s\) above. Such a
comparison under tame scalar extension is the torus case of comparing
Moy–Prasad isomorphisms over \(K\) and \(K'\), as in the equivariance
part of Theorem 13.5.1 of Kaletha–Prasad. Registered texts:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`;
`serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
