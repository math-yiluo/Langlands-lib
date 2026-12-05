# The torus Moy–Prasad comparison under ramified scalar extension

Let \(F\) be a non-archimedean local field and \(L\subseteq F^{\mathrm{sep}}\)
a finite extension carrying a compatible local-field structure
(`FiniteDimensional F L`, `ValuativeExtension F L`) with ramification index
\(e>0\) (`IsRamificationIndex F L e`). Write \(K\) and \(K'\) for the maximal
unramified extensions of \(F\) and \(L\) inside their separable closures
(`inertiaFixedField`), \(O\) and \(O'\) for their valuation rings
(`fixedFieldIntegers`), and fix an isomorphism
\(j\colon F^{\mathrm{sep}}\to L^{\mathrm{sep}}\) over \(L\). The map
\(K\to K'\) is an arbitrary algebra structure together with a hypothesis
`hj` saying that its `algebraMap` is the map `inertiaFixedFieldMap F L j`
induced by \(j\). For a commutative group scheme \(T\) over \(K\) write
\(T_{K'}\) for its base change as a commutative group scheme,
`(CommGroupScheme.baseChange (baseMap K K')).obj T`.

## Main statement

For a torus \(T\) over \(K\) and depths \(0<r\le s\le 2r\), the Library's
`moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak` (module
`KPMoyPrasadProductHom`) is the Moy–Prasad isomorphism
\(T(K)_r/T(K)_s\cong \mathfrak t(K)_r/\mathfrak t(K)_s\) of Kaletha–Prasad
Proposition B.6.9 for a weakly induced torus (Definition B.6.2), read as a
homomorphism on the depth-\(r\) subgroup `minimalCongruentPoints F T hT r`
with values in the quotient of the depth-\(r\) Lie lattice
`minimalCongruentLie F T hT r` by the depth-\(s\) one. For a point map
\(f\) and an additive tangent map \(d\), the Library's
`MoyPrasadHom.Commutes f d φ φ'` (module `KPMoyPrasadCongruenceHom`) says:
whenever \(g'=f(g)\), \(Y=d(X)\) and \(\varphi(g)=[X]\), also
\(\varphi'(g')=[Y]\).

The module defines the two scalar extension maps with values in the base
change \(T_{K'}\):

- `MaximalUnramified.torusRationalExtend F L T : T(K) →* T_{K'}(K')`, which
  is the Library's `rationalExtend K K' T.toGrp`;
- `MaximalUnramified.torusLieExtend F L T : Lie(T) →+ Lie(T_{K'})` (on
  `GenericLie O T.toGrp` and `GenericLie O' (T_{K'}).toGrp`), which is the
  Library's `GenericLie.baseChangeMap O O' K' T.toGrp`: a dual-number point
  is pushed along \(K[\varepsilon]\to K'[\varepsilon]\).

Only their codomains are restated, as the tangent vectors and points of the
commutative group scheme \(T_{K'}\).

`RamifiedTorusMoyPrasadCommutesStatement` says: let \(T\) be a torus over
\(K\) with affine underlying scheme, weakly induced over \(F\), whose base
change \(T_{K'}\) is a torus with affine underlying scheme, weakly induced
over \(L\). Let \(D\) be a `WeaklyInducedFactorization F T`, that is, an
induced torus \(U\) with homomorphisms \(i\colon T\to U\) and
\(t\colon U\to T\) such that \(t\circ i\) is multiplication by an integer
prime to the residue characteristic; assume that \(U\) and \(U_{K'}\) have
affine underlying schemes and that \(U_{K'}\) is an induced torus. Then for
all depths
\[
0<r\le s\le 2r,\qquad 0<n\le m\le 2n,\qquad m\le e\cdot s,
\]
`MoyPrasadHom.Commutes (torusRationalExtend F L T) (torusLieExtend F L T)`
holds between `moyPrasadWeaklyInducedTorusHom F T` at \((r,s)\) and
`moyPrasadWeaklyInducedTorusHom L T_{K'}` at \((n,m)\). The theorem
`ramifiedTorusMoyPrasadCommutes` proves the statement for every universe
`u`.

## Further declarations

- `GenericLie.baseChangeMap_map`: for a field extension \(K\to L\) and a
  homomorphism \(f\colon G\to H\) of affine group schemes over \(K\),
  scalar extension of tangent vectors commutes with the differentials of
  \(f\) and of its base change \(f_L\). `MaximalUnramified.baseChangeMap_groupHom`,
  `MaximalUnramified.rationalExtend_groupHom`, `torusLieExtend_groupHom` and
  `torusRationalExtend_groupHom` are the forms for homomorphisms of
  commutative group schemes over \(K\) and the extension \(K\to K'\).
- `TorusMoyPrasadCharacterRelation.mono`: the first-order character
  relation at depth \(s\) implies it at every smaller depth.
- `map_mem_minimalCongruentLie_of_relationTransport`: let \(U\) over \(K\)
  and \(V\) over \(K'\) be induced tori (here \(F\) and \(L\) are arbitrary
  non-archimedean local fields), \(c>0\), \(P\colon U(K)\to V(K')\) a map
  and \(d\colon \operatorname{Lie}(U)\to\operatorname{Lie}(V)\) an additive
  map such that the relation `TorusMoyPrasadCharacterRelation F U s g X`
  implies `TorusMoyPrasadCharacterRelation L V (c*s) (P g) (d X)` for all
  \(s,g,X\). Then \(d\) maps the depth-\(s\) Lie lattice of \(U\) into the
  depth-\(c s\) Lie lattice of \(V\) for \(s>0\).
- `minimalCongruentMoyPrasadOfInduced_of_relationTransport`: with \(U,V,P,d\)
  as above and depths \(0<r\le s\le 2r\), \(0<n\le m\le 2n\), \(m\le cs\):
  if the induced comparison of \(U\) sends the class of \(q\in U(K)_r\) to
  the class of \(Z\), and \(q'=P(q)\in V(K')_n\), \(Z'=d(Z)\) lies in the
  depth-\(n\) Lie lattice, then the induced comparison of \(V\) sends the
  class of \(q'\) to the class of \(Z'\).
- `moyPrasadWeaklyInducedTorusHom_commutes_of_relationTransport`: let \(T\)
  over \(K\) and \(T_2\) over \(K'\) be weakly induced tori with induced
  power factorizations \(D\) (through \(U\)) and \(D_2\) (through \(U_2\)),
  let \(P_T\colon T(K)\to T_2(K')\) be a group homomorphism and
  \(d_T\colon \operatorname{Lie}(T)\to\operatorname{Lie}(T_2)\) additive, and
  let \(P_U\), \(d_U\) between \(U\) and \(U_2\) carry the character relation
  from depth \(s\) to depth \(cs\) and commute with the two inclusions
  (\(P_U\circ i = i_2\circ P_T\) on points, \(d_U\circ di=di_2\circ d_T\) on
  tangent vectors). Then for \(0<r\le s\le 2r\), \(0<n\le m\le 2n\) and
  \(m\le cs\) the weakly induced comparisons of \(T\) and \(T_2\) commute
  with \((P_T,d_T)\).
- `MaximalUnramified.WeaklyInducedFactorization.baseChangeOfInduced`: an
  induced power factorization \(D\) of \(T\) whose induced torus stays
  induced over \(K'\) gives one of \(T_{K'}\): the induced torus
  \(U_{K'}\), the base-changed inclusion and transfer, and the same degree,
  which stays prime to the residue characteristic because \(F\) and \(L\)
  have the same residue characteristic.
- For the maps `torusRationalExtend` and `torusLieExtend`, the character
  relation at depth \(s\) over \(F\) gives the relation at depth \(e s\) over \(L\)
  by `MaximalUnramified.torusMoyPrasadCharacterRelation_ramified`.
- `MaximalUnramified.WeaklyInducedFactorization.torusLieExtend_baseChangeOfInduced`:
  `torusLieExtend` commutes with the differentials of the inclusions of
  \(D\) and of its base change.
- `MaximalUnramified.moyPrasadWeaklyInducedTorusHom_commutes_torusExtend`:
  the main statement in section form.

## Proof

*Lie lattices.* For an induced torus \(U\) and \(Y\) in its depth-\(s\) Lie
lattice, the Library's `torusMoyPrasadCharacterRelation_one_of_mem`
(module `TorusFiltration/InducedLieCharacterDepth`) gives the relation
`TorusMoyPrasadCharacterRelation F U s 1 Y`, and likewise for \(Y=0\). The
hypothesis on \((P,d)\) gives the relations at depth \(cs\) for
\((P(1),d(Y))\) and \((P(1),d(0))\). Two tangent vectors satisfying the
relation with the same point differ by an element of the depth-\(cs\) Lie
lattice of the induced torus \(V\)
(`sub_mem_minimalCongruentLie_of_induced_characterRelation`), so
\(d(Y)-d(0)=d(Y)\) lies in it.

*Induced tori.* By `minimalCongruentMoyPrasadOfInduced_characterRepresentative`,
the class of \(q\) is sent to the class of some \(Z_0\) satisfying the
relation with \(q\) at depth \(s\), and the class of \(q'\) to the class of
some \(Z_1\) satisfying the relation with \(q'\) at depth \(m\). From
\([Z]=[Z_0]\), \(Z-Z_0\) lies in the depth-\(s\) lattice, so
\(d(Z)-d(Z_0)\) lies in the depth-\(cs\) lattice of \(V\), hence in the
depth-\(m\) lattice because \(m\le cs\) and the lattices decrease
(`minimalCongruentLie_antitone`). The transported relation for
\((P(q),d(Z_0))=(q',d(Z_0))\) at depth \(cs\), weakened to depth \(m\), and
the uniqueness lemma give \(Z_1-d(Z_0)\) in the depth-\(m\) lattice.
Hence \(Z_1-Z'\) lies there and \([Z_1]=[Z']\).

*Weakly induced tori.* The weakly induced comparison of \(T\) is the one
built from any factorization
(`minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization`), and on the
image of the inclusion it is the induced comparison of \(U\)
(`WeaklyInducedFactorization.moyPrasadAddEquiv_square`). So
\(\varphi_T(g)=[X]\) gives that the induced comparison of \(U\) sends
\([i(g)]\) to \([di(X)]\). The naturality hypotheses identify
\(P_U(i(g))\) with \(i_2(g')\) and \(d_U(di(X))\) with \(di_2(Y)\), so the
induced step gives that the comparison of \(U_2\) sends \([i_2(g')]\) to
\([di_2(Y)]\). By the square for \(D_2\) this is the image of
\(\varphi_{T_2}(g')\) under the Lie quotient map of the inclusion, which
is injective because the composite with the transfer is multiplication by
a unit (`WeaklyInducedFactorization.inclusion_lieQuotient_injective`). So
\(\varphi_{T_2}(g')=[Y]\).

*Scalar extension.* Take \(T_2=T_{K'}\), \(D_2\) the base-changed
factorization, \(P_T,d_T\) and \(P_U,d_U\) the scalar extension maps and
\(c=e\). Both naturality hypotheses follow from
`torusRationalExtend_groupHom` and `torusLieExtend_groupHom` (base change
of the differential, `GenericLie.baseChangeMap_map`, which comes from the
Library's `Lie.kernelFieldExtension_target`), and the relation transport
is `torusMoyPrasadCharacterRelation_ramified`.

## Sources

The torus comparison is Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition B.6.9 and its proof, printed pp. 673–674
(PDF pp. 704–705), for weakly induced tori in the sense of Definition B.6.2,
printed p. 669 (PDF p. 700). The compatibility proved here is not stated in
the book; it is derived from the first-order character description of the
torus comparison in that proof (on coordinates \(1+x\mapsto x\), so
\(\chi(g)-1\equiv d\chi(X)\) up to depth \(s\)) together with the scaling of
the normalized valuation by the ramification index (Serre, *Local Fields*,
Chapter I §4), which enters through
`MaximalUnramified.torusMoyPrasadCharacterRelation_ramified`. It is a step
toward comparing the Moy–Prasad isomorphisms of a group over \(F\) and over
a tamely ramified extension, as in Kaletha–Prasad Theorem 13.5.1.
