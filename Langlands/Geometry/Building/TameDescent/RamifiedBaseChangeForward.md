# Scalar extension of depth groups and Lie lattices along \(F^{\mathrm{ur}}\to L^{\mathrm{ur}}\)

Let \(L/F\) be a finite extension of non-archimedean local fields, with
\(L\) inside a separable closure \(\Omega=F^{\mathrm{sep}}\), and let
\(j:\Omega\cong L^{\mathrm{sep}}\) be an \(L\)-isomorphism. Write
\(K=F^{\mathrm{ur}}\) and \(K'=L^{\mathrm{ur}}\) (`inertiaFixedField`) with
integers \(\mathcal O\) and \(\mathcal O'\) (`fixedFieldIntegers`), and
assume that the given algebra map \(K\to K'\) is the one induced by \(j\)
(`inertiaFixedFieldMap F L j`). Let \(H\) be an affine group over \(K\),
\(B\) building data of \(H\) over \(K\) with maximal split torus \(S\),
and \(R\) a base change of \(B\) to \(K'\) for the valuation of \(K'\)
(`IntegerValuationBuildingData.BaseChange (valuation L) B`), whose
building data `R.buildingData` live on \(H_{K'}\). Write
\(G(K)^{\mathrm{mc}}_{x,t}\) for `B.minimalCongruentMoyPrasad hT x t` and
\(\operatorname{Lie}(\mathcal G_{x,t})\) for `B.moyPrasadDepthLie hT x t`,
the Lie lattice of a smooth model with integral points
\(G(K)^{\mathrm{mc}}_{x,t}\); similarly for `R.buildingData` at a point
\(y\). The scalar extension maps are \(H(K)\to H(K')\) (`rationalExtend`)
and \(\operatorname{Lie}(H)\to\operatorname{Lie}(H_{K'})\) on generic
tangent vectors (`GenericLie.baseChangeMap`).

## Main statement

`MaximalUnramified.RamifiedBaseChangeForwardStatement` (universe parameter
`u`, proved by `MaximalUnramified.ramifiedBaseChangeForward`) assumes, in
the setting above:

- \(K'/K\) is finite Galois;
- \(e>0\) is the ramification index of \(L/F\) (`IsRamificationIndex F L e`);
- the centralizers \(Z\) of \(B\) and \(Z'\) of `R.buildingData` are tori,
  and these tori are weakly induced (`IsWeaklyInducedTorus`);
- \(E\subseteq\Omega\) is a finite Galois extension of \(K\) splitting
  \(Z\), and \([K':K]\) and \([E:K]\) are coprime;
- \(D\) is an induced power factorization of \(Z\)
  (`WeaklyInducedFactorization`: an induced torus \(U\) with maps
  \(Z\to U\to Z\) whose composite is multiplication by an integer prime to
  the residue characteristic) such that \(U_{K'}\) is an induced torus,
  and the underlying schemes of \(U\) and \(U_{K'}\) are affine;
- \(x\) and \(y\) are points of the apartments of \(B\) and of
  `R.buildingData` such that, for every nonzero character \(a\) of \(S\)
  and every real \(r\), \(U_{a,x,r}\) is the preimage under
  \(H(K)\to H(K')\) of \(U_{a_{K'},y,e r}\), where \(a_{K'}\) is the pulled
  back character (`characterLattice.baseChange`).

It concludes that for \(r>0\) and \(n\le e\cdot r\), scalar extension
carries \(G(K)^{\mathrm{mc}}_{x,r}\) into \(G(K')^{\mathrm{mc}}_{y,n}\), and
carries \(\operatorname{Lie}(\mathcal G_{x,r})\) into
\(\operatorname{Lie}(\mathcal G_{y,n})\).

The same statement with the hypotheses as arguments is
`MaximalUnramified.BuildingData.baseChange_forward`.

## Other results

- `MaximalUnramified.BuildingData.exists_blockVectorLie_rootBlockLie`: for
  building data \(B\) over \(K\) of a smooth group, a point \(x\), a depth
  \(t\) and an indivisible relative root \(a\), there is a block vector
  coordinate \(\theta\) of \(a\) (`IsBlockVectorLie`) such that every
  element of
  \(\operatorname{Lie}(\mathcal G_{x,t})\cap(\mathfrak g_a+\mathfrak g_{2a})\)
  (`moyPrasadRootBlockLie`) is \(\theta(v)+\theta_W(w)\), where
  \(\theta_W\) is the vector coordinate of \(2a\) (`rootVectorLie`),
  \(v\in U_{a,x,t}\) and \(w\) lies in the doubled-root filtration at depth
  \(t\) (\(U_{2a,x,t}\) when \(2a\) is a root, trivial otherwise).
- In the namespace `MaximalUnramified.BuildingData`, for an abstract local
  field \(L\) with a map \(K\to K'\):
  - `rationalExtend_mem_filtration_of_comparison`: under the comparison
    of root filtrations above, scalar extension carries \(U_{c,x,r}\) into
    \(U_{c_{K'},y,n}\) for every root \(c\) and \(n\le e\cdot r\);
  - `minimalCongruentMoyPrasad_le_comap`: if scalar extension carries the
    depth-\(r\) minimal congruent subgroup of \(Z\) into the depth-\(n\) one
    of \(Z'\) and every \(U_{c,x,r}\) into \(U_{c_{K'},y,n}\), then it carries
    \(G(K)^{\mathrm{mc}}_{x,r}\) into \(G(K')^{\mathrm{mc}}_{y,n}\);
  - `baseChangeMap_mem_moyPrasadDepthLie`: if scalar extension carries the
    depth-\(r\) Lie lattice of \(Z\) into the depth-\(n\) one of \(Z'\) and
    every \(U_{c,x,r}\) into \(U_{c_{K'},y,n}\), then it carries
    \(\operatorname{Lie}(\mathcal G_{x,r})\) into
    \(\operatorname{Lie}(\mathcal G_{y,n})\).
- `genericLie_map_natCast_zsmul_id`: the differential of multiplication by
  \(n\) on a torus is multiplication by \(n\).
- `MaximalUnramified.torusLieExtend_mem_minimalCongruentLie`: for a torus
  \(T\) over \(K\) with an induced power factorization \(D\) whose induced
  torus stays induced over \(K'\), scalar extension carries the depth-\(r\)
  Lie lattice of \(T\) (`minimalCongruentLie`) into the depth-\(n\) Lie
  lattice of \(T_{K'}\), for \(r>0\) and \(n\le e\cdot r\).

## Proof

Root filtrations. By the comparison hypothesis, the image of
\(g\in U_{c,x,r}\) lies in \(U_{c_{K'},y,e r}\), which is contained in
\(U_{c_{K'},y,n}\) because the root filtrations decrease with the depth
(`KPApartmentData.filtration_antitone`).

Depth groups. The group \(G(K)^{\mathrm{mc}}_{x,r}\) is generated by the
image of the minimal congruent subgroup of \(Z\) and the root filtrations
\(U_{b,x,r}\) (`minimalCongruentMoyPrasad_eq_sup_iSup`), and the same holds
for `R.buildingData` at \(y\). Scalar extension commutes with the
inclusion of the centralizer
(`MaximalUnramified.BuildingData.rationalExtend_centralizer_j`) and pulls
roots back to roots
(`IntegerValuationBuildingData.BaseChange.baseChange_mem_relativeRoots`). For the torus part,
the torus reflection
`MaximalUnramified.comap_minimalCongruentPoints_mulDepth_of_coprime`
(module `Langlands.Geometry.Building.TameDescent.RamifiedTorusReflection`)
identifies the depth-\(r\) subgroup of \(Z\) with the preimage of the
depth-\(e r\) subgroup of \(Z'\); this lies in the depth-\(n\) subgroup
(`minimalCongruentPoints_antitone`).

Torus Lie lattices. Let \(D\) consist of \(i:T\to U\), \(t:U\to T\) with
\(t\circ i=d\) and \(D'\) its base change to \(K'\)
(`WeaklyInducedFactorization.baseChangeOfInduced`). For \(X\) in the
depth-\(r\) lattice of \(T\), \(di(X)\) lies in the depth-\(r\) lattice of
\(U\) (`map_minimalCongruentLie_le`). For induced tori, scalar extension
carries the depth-\(r\) lattice into the depth-\(e r\) lattice
(`map_mem_minimalCongruentLie_of_relationTransport` with the ramified
character relation `torusMoyPrasadCharacterRelation_ramified`), hence into
the depth-\(n\) lattice (`minimalCongruentLie_antitone`). Scalar extension
commutes with \(di\)
(`WeaklyInducedFactorization.torusLieExtend_baseChangeOfInduced`), so
\(di'(Y)\) lies in the depth-\(n\) lattice of \(U_{K'}\) for the extension
\(Y\) of \(X\). Applying \(dt'\) gives \(d\cdot Y\) in the depth-\(n\)
lattice of \(T_{K'}\) (`GenericLie.map_comp`,
`genericLie_map_natCast_zsmul_id`), and \(d\) is a unit of \(\mathcal O'\)
(`isUnit_natCast_fixedFieldIntegers_of_coprime`), so \(Y\) lies in it.

Depth Lie lattices. The lattice \(\operatorname{Lie}(\mathcal G_{x,r})\)
is the sum of the image of the torus lattice and of its root-space parts
\(\operatorname{Lie}(\mathcal G_{x,r})\cap(\mathfrak g_a+\mathfrak g_{2a})\)
for the indivisible roots \(a\) (`unramifiedMoyPrasadLieGrading`). The
torus part is handled by the hypothesis on \(Z\), the compatibility of
scalar extension with differentials (`GenericLie.baseChangeMap_map`) and
`minimalCongruentTorusLie_le_moyPrasadDepthLie` for `R.buildingData`. For a
root-space part, `exists_blockVectorLie_rootBlockLie` writes an element as
\(\theta(v)+\theta_W(w)\). Its proof takes root group realizations and
smooth block models with integral points the blocks
(`RelativeRoot.rootSubgroupRealization`, `exists_rootBlockModel`), the
decomposition of the Lie lattice through the block models
(`lieLattice_eq_minimalCongruentTorusLie_sup_iSup`,
`inf_rootLieSpace_eq_of_iSup`) and the coordinate description of block
model Lie lattices (`exists_blockVectorLie_of_models`). Scalar extension
carries \(\theta(v)\) to \(\theta'(v_{K'})\) for a block vector coordinate
\(\theta'\) of the pulled back root
(`IntegerValuationBuildingData.BaseChange.blockVectorLie_eq`), and
\(\theta_W(w)\) to the vector coordinate of \(w_{K'}\)
(`IntegerValuationBuildingData.BaseChange.rootVectorLie_eq`). Moreover
\(v_{K'}\in U_{a_{K'},y,n}\), and \(w_{K'}\) lies in the doubled-root
filtration at depth \(n\)
(`MaximalUnramified.BuildingData.rationalExtend_mem_filtration_two_smul`).
So the image lies in the depth-\(n\) root-space part of `R.buildingData`
(`blockVectorLie_add_mem_moyPrasadRootBlockLie`).

The closed statement. When Lean elaborates the definition
`RamifiedBaseChangeForwardStatement`, it abstracts the nested instance
proofs into auxiliary lemmas. Its hypotheses then agree with the binder
types of `baseChange_forward` only up to proof irrelevance inside
reducible definitions, which the elaborator's unifier unfolds completely.
`ramifiedBaseChangeForward` therefore assigns the application of the
theorem to the hypotheses directly, and the kernel type checks it.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): weakly
induced tori, Definition B.6.2; the minimal congruent filtration, §B.10;
Theorem 13.5.1 (§13.5), which the book proves over the maximal unramified
extension and descends along that extension. The inclusions of depth
groups and Lie lattices along \(F^{\mathrm{ur}}\to L^{\mathrm{ur}}\), with
the depth scaled by the ramification index, are not stated in the book.
They are derived here from the generation of the depth groups and the
grading of their Lie lattices, the block coordinates, the torus reflection
and the ramified character relation cited above. Registered text:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
