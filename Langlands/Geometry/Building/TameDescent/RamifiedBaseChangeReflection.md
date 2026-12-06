# Group reflection for the base change along \(F^{\mathrm{ur}}\to L^{\mathrm{ur}}\)

Let \(L/F\) be a finite extension of non-archimedean local fields, with
\(L\) inside a separable closure \(\Omega=F^{\mathrm{sep}}\), and let
\(j:\Omega\cong L^{\mathrm{sep}}\) be an \(L\)-isomorphism. Write
\(K=F^{\mathrm{ur}}\) and \(K'=L^{\mathrm{ur}}\) for the maximal
unramified extensions (`inertiaFixedField`), and assume that the given
algebra map \(K\to K'\) is the one induced by \(j\)
(`inertiaFixedFieldMap F L j`) and that \(K'/K\) is finite Galois.

Let \(H\) be an affine group over \(K\), \(B\) building data of \(H\) over
\(K\) (`BuildingData F H`) with maximal split torus \(S\), and \(R\) a
base change of \(B\) to \(K'\) for the valuation of \(K'\)
(`IntegerValuationBuildingData.BaseChange (valuation L) B`). Its building
data `R.buildingData` live on the base change \(H_{K'}\), with the base
changed torus \(S_{K'}\). For a point \(x\) of the apartment of \(B\) and
\(t\ge 0\) write \(G(K)^{\mathrm{mc}}_{x,t}\) for the minimal congruent
Moy–Prasad subgroup `B.minimalCongruentMoyPrasad hT x t`, and similarly
\(G(K')^{\mathrm{mc}}_{y,t}\) for `R.buildingData` at a point \(y\) of its
apartment.

## Main statement

`MaximalUnramified.RamifiedBaseChangeGroupReflectionStatement` (universe
parameter `u`, proved by `MaximalUnramified.ramifiedBaseChangeGroupReflection`)
assumes, in the setting above:

- \(e>0\) is the ramification index of \(L/F\) (`IsRamificationIndex F L e`);
- the centralizers \(Z\) of \(B\) and \(Z'\) of `R.buildingData` are tori,
  and these tori are weakly induced (`IsWeaklyInducedTorus`);
- \(E\subseteq\Omega\) is a finite Galois extension of \(K\) splitting
  \(Z\), and the degrees \([K':K]\) and \([E:K]\) are coprime;
- \(x\) and \(y\) are points of the apartments of \(B\) and of
  `R.buildingData` such that, for every nonzero character \(a\) of \(S\)
  and every real \(r\), the root filtration subgroup \(U_{a,x,r}\) of \(B\)
  is the preimage under \(H(K)\to H(K')\) (`rationalExtend`) of the root
  filtration subgroup \(U_{a_{K'},y,e r}\) of `R.buildingData`, where
  \(a_{K'}\) is the pulled back character of \(S_{K'}\)
  (`characterLattice.baseChange`);
- \(y\) is fixed by the action of \(\operatorname{Gal}(K'/K)\) on root
  function families by coefficient conjugation
  (`RootFunctionFamily.galoisAction`);
- \([K':K]\) is a unit in the valuation ring of \(K'\).

It concludes that for every \(t>0\) the preimage of
\(G(K')^{\mathrm{mc}}_{y,e t}\) under \(H(K)\to H(K')\) is contained in
\(G(K)^{\mathrm{mc}}_{x,t}\).

The same statement with the hypotheses as arguments is
`MaximalUnramified.BuildingData.comap_minimalCongruentMoyPrasad_mulDepth_le`.

## Other results

In the namespace `MaximalUnramified.BuildingData`:

- `mem_torusImage_of_rationalExtend_mem` (torus factor): under the
  hypotheses on \(e\), \(Z\), \(Z'\) and \(E\) above and for \(t>0\),
  if the image of
  \(g\in H(K)\) in \(H(K')\) lies in the image of the depth-\(e t\)
  minimal congruent subgroup of \(Z'\), then \(g\) lies in the image of
  the depth-\(t\) minimal congruent subgroup of \(Z\).
- `mem_of_rationalExtend_mem_filtrationBlock` (root factor): if \(Z\) is
  a torus, \(K'/K\) is finite Galois, \([K':K]\) is a unit in the valuation ring of \(K'\),
  and \(x\), \(y\) satisfy the two conditions above, then for every root
  \(a\) of `R.buildingData` and \(t\ge 0\), an element \(g\in H(K)\) whose
  image lies in the root block \(U_{a,y,e t}U_{2a,y,e t}\) lies in
  \(G(K)^{\mathrm{mc}}_{x,t}\).

## Proof

Reduction to the factors. By
`comap_minimalCongruentMoyPrasad_le_of_factor_reflection` (module
`Langlands.Geometry.Building.TameDescent.RamifiedGroupReflection`) it suffices that coefficient
conjugation by \(\operatorname{Gal}(K'/K)\) preserves the root groups of
`R.buildingData` and the image of its centralizer, and that every factor
of the ordered factorization of \(G(K')^{\mathrm{mc}}_{y,e t}\) descends:
an element of \(H(K)\) whose image lies in one factor lies in
\(G(K)^{\mathrm{mc}}_{x,t}\). Conjugation carries the root group of a
character \(c\) to the root group of its Galois conjugate
(`RelativeRoot.rationalConjugate_mem_subgroup_iff`), and every character of
the split torus is Galois fixed
(`TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus`). The image
of the centralizer is preserved because conjugation commutes with its
inclusion (`rationalConjugate_map`). The factors are the image of the
minimal congruent subgroup of \(Z'\) and the root blocks, and both kinds
lie in \(G(K)^{\mathrm{mc}}_{x,t}\) after descent
(`Langlands.BruhatTits.IntegralModels.minimalCongruentFactorSet_subset`).

Torus factor. Suppose the image of \(g\) is \(\iota'(z)\) for \(z\) in the
depth-\(e t\) minimal congruent subgroup of \(Z'(K')\), where \(\iota'\)
is the inclusion of the centralizer. The image of \(g\) is Galois fixed
(`rationalConjugate_rationalExtend`) and \(\iota'\) is injective
(`BuildingData.centralizer_map_injective`), so \(z\) is Galois fixed and
hence the image of some \(z_0\in Z(K)\) (`exists_rationalExtend_eq_of_fixed`).
By the torus reflection
`MaximalUnramified.comap_minimalCongruentPoints_mulDepth_of_coprime`
(module
`Langlands.Geometry.Building.TameDescent.RamifiedTorusReflection`), \(z_0\) lies in the
depth-\(t\) minimal congruent subgroup of \(Z\). Finally \(g=\iota(z_0)\),
since both have the same image in \(H(K')\)
(`MaximalUnramified.BuildingData.rationalExtend_centralizer_j`) and \(H(K)\to H(K')\) is injective
(`rationalExtend_injective_of_isAffine`).

Root factor. A root of `R.buildingData` is the pullback \(a_{K'}\) of a
character \(a\) of \(S\) (`characterLattice.baseChangeEquiv`), and \(a\) is
a root of \(B\) (`mem_roots_baseChange_iff`). Coefficient conjugation by
\(\sigma\) carries the root filtration of `R.buildingData` at \(y\) and a
character \(c\) to the root filtration at \(\sigma y\) and \(\sigma c\)
(`rationalConjugate_mem_rootFiltration_iff`). Both are fixed, so every
root filtration subgroup at \(y\) is stable, and so is the doubled-root
filtration (the subgroup \(U_{2c,y,r}\) when \(2c\) is a root, and the
trivial group otherwise). The valuation of \(K'\) is surjective onto
\(\mathbb Z\) (`MaximalUnramified.valuation_surjective`) with Henselian
valuation ring (`MaximalUnramified.valuationSubring_isHenselian`), and
\(H_{K'}\) is quasi-split (`MaximalUnramified.isQuasiSplit`). So the block descent
`IntegerValuationBuildingData.exists_rationalExtend_filtrationBlock_factors`
(module `Langlands.Geometry.Building.TameDescent.RamifiedBlockDescent`) writes \(g=u_0v_0\) with
\(u_0,v_0\in H(K)\) whose images lie in \(U_{a_{K'},y,e t}\) and in the
doubled-root filtration. By the comparison of filtrations at \(x\) and
\(y\), \(u_0\in U_{a,x,t}\). If \(2a\) is a root, the same comparison for
\(2a\) (whose pullback is \(2a_{K'}\)) gives \(v_0\in U_{2a,x,t}\);
otherwise \(2a_{K'}\) is not a root, the image of \(v_0\) is trivial and
\(v_0=1\). Hence \(g\) lies in the root block \(U_{a,x,t}U_{2a,x,t}\) of
\(B\), and so in \(G(K)^{\mathrm{mc}}_{x,t}\).

The closed statement. When Lean elaborates the definition
`RamifiedBaseChangeGroupReflectionStatement`, it abstracts the nested
instance proofs into auxiliary lemmas. Its hypotheses then agree with the
binder types of `comap_minimalCongruentMoyPrasad_mulDepth_le` only up to
proof irrelevance inside reducible definitions (the fields
`inertiaFixedField`, the base changed group and its building data), and
the elaborator's unifier unfolds these completely.
`ramifiedBaseChangeGroupReflection` therefore assigns the application of
the theorem to the hypotheses directly, and the kernel type checks it.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): Theorem 13.5.1
(§13.5) compares Moy–Prasad quotients with Lie algebra quotients when the
torus is weakly induced (alternative (1)). The book proves it over the
maximal unramified extension and descends it along that extension.
Proposition 12.9.4 identifies concave filtration groups and their integral
models with fixed points under a tame Galois group. The present reflection
of minimal congruent subgroups along \(F^{\mathrm{ur}}\to L^{\mathrm{ur}}\),
with the depth scaled by the ramification index, is not stated in the
book. It is derived from the ordered factorization of minimal congruent
subgroups, the factorwise Galois descent of root blocks and the torus
reflection cited above. Registered text:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
