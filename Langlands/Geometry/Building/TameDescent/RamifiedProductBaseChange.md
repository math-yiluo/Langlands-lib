# Roots, root spaces and root coordinates under scalar extension of building data

## Setting

Let \(k\to K\) be a field extension, \(G\) an affine group over \(k\), locally
of finite type, \(T\) a commutative group scheme over \(k\) and
\(i\colon T\to G\) a homomorphism. Write \(T_K\), \(G_K\) and \(i_K\) for the
base changes (`(CommGroupScheme.baseChange (algebraBaseMap k K)).obj T`,
`(GroupScheme.baseChange (algebraBaseMap k K)).obj G` and `.map i`; for a
group \(H\) the base change \(H_K\) is also written `baseChanged k K H`),
\(a\mapsto a_K\) for the pullback of characters
(`characterLattice.baseChange`), \(g\mapsto g_K\) for scalar extension of
rational points (`rationalExtend k K G`) and \(X\mapsto X_K\) for scalar
extension of tangent vectors (`GenericLie.baseChangeMap R R' K G`, for rings
\(R\to k\) and \(R'\to K\)). An indivisible root (`indivisibleRoots i`) is a
root \(a\) of \(i\) that is not \(m b\) for a root \(b\) and an integer
\(m\ge 2\). The span of the positive multiples of a character \(a\)
(`positiveWeightSpan i a`) is the sum of the weight spaces
\(\mathfrak g_{na}\), \(n\ge 1\), in \(\operatorname{Lie}(G)\).

## Declarations

*Generic statements* (namespace `Langlands.GroupScheme.RelativeRoot`):

- `baseChange_mem_indivisibleRoots`: if \(T\) is a split torus and \(a\) is
  an indivisible root of \(i\), then \(a_K\) is an indivisible root of
  \(i_K\).
- `kernelFieldExtension_mem_positiveWeightSpan` and
  `baseChangeMap_mem_positiveWeightSpan`: scalar extension of tangent
  vectors (`Lie.kernelFieldExtension` on the Lie kernel, and
  `GenericLie.baseChangeMap` on generic tangent vectors) carries the span
  of the positive multiples of \(a\) into the span of the positive multiples
  of \(a_K\).

*Building data on the literal base change* (namespace
`Langlands.Geometry.Building.IntegerValuationBuildingData`). Let \(v\) and
\(w\) be valuations of \(k\) and \(K\) with values in
\(\mathbb Z\cup\{0\}\) (written multiplicatively), \(H\) an affine group
over \(k\) and \(B\) building data for \(H\) over \((k,v)\)
(`IntegerValuationBuildingData v H`) with maximal split torus
\(i\colon S\to H\) and centralizer datum \(Z\to H\).

- `baseChange_refl_based`: the identities of \(S_K\) and \(H_K\) form a
  based isomorphism of \(i_K\) with itself.
- `BaseChange w B` (structure): the data needed for building data over
  \((K,w)\) on the literal base change \(i_K\colon S_K\to H_K\). Its fields
  say that \(H_K\) is connected reductive and \(i_K\) is a maximal split
  torus, and give a centralizer datum of \(i_K\) (`reference`), an apartment
  class over \(K\) (`apartment`) and the compatibility of that class with
  the base-changed centralizer datum of \(B\) (`isOmegaCompatible`). The
  reference datum is used only to certify that restriction evaluation for
  the base-changed centralizer \(Z_K\) is bijective
  (`CentralizerDatum.baseChangeOfBasedIso`, module
  `CentralizerDatumBaseChange`): this is the map
  \(V(S_K)\to\operatorname{Hom}(X^*_K(Z_K),\mathbb R)\) from the real
  cocharacter space of \(S_K\) sending \(v\) to
  \(\chi\mapsto\langle\chi|_{S_K},v\rangle\) (`restrictionEvaluation`,
  module `BruhatTits/Cartan/CentralizerValuation`). Restriction of rational
  characters itself need not be surjective.
- `BaseChange.centralizerData`: the centralizer datum of \(i_K\) whose
  group, inclusion and torus factorization are the literal base changes of
  those of \(B\).
- `BaseChange.buildingData`: the building data
  `baseChangeData B …` over \((K,w)\) on \(i_K\) with this centralizer datum
  (module `TameDescent/RamifiedPointTransport` describes `baseChangeData`).
- `BaseChange.baseChange_mem_relativeRoots`,
  `BaseChange.baseChange_mem_indivisibleRoots` and
  `BaseChange.baseChangeMap_mem_positiveWeightSpan`: the three facts above
  for \(B\) and `R.buildingData`; a root of \(B\) pulls back to a root.
- `BaseChange.rootVectorLie_eq`: for nonzero characters \(a\) of \(S\) and
  \(a'=a_K\) of \(S_K\), both without higher roots, and \(g\) in the root
  group \(U_a(k)\), the scalar extension of the root vector coordinate
  `rootVectorLie` of \(g\) is the root vector coordinate of \(g_K\) for
  \(a'\). This is `rootVectorLie_baseChangeData` (module
  `RootVectorLieFieldExtension`) for the data of `R`.
- `BaseChange.blockVectorLie_eq`: for a nonzero character \(a\) such that
  \(2a\) has no higher roots, block vector coordinates \(\theta\) of \(B\)
  at \(a\) and \(\theta'\) of `R.buildingData` at \(a_K\)
  (`IsBlockVectorLie`), and \(g\in U_a(k)\), the scalar extension of
  \(\theta(g)\) is \(\theta'(g_K)\). This is `IsBlockVectorLie.baseChangeMap_eq`
  (module `RootBlockVectorFieldExtension`).

*Root blocks over two local fields* (namespace
`Langlands.Geometry.Building.MaximalUnramified.BuildingData`). Let \(F\) and
\(L\) be non-archimedean local fields with maximal unramified extensions
\(K_F\), \(K_L\) and valuation rings \(O_F\), \(O_L\) (`inertiaFixedField`,
`fixedFieldIntegers`), and let \(B\) and \(C\) be building data
(`MaximalUnramified.BuildingData`) for groups \(H\) over \(K_F\) and \(H'\)
over \(K_L\), with apartment points \(x\) and \(y\).

- `rootBlockSubgroup_le_comap`: let \(P\colon H(K_F)\to H'(K_L)\) be a group
  homomorphism and \(a\), \(a'\) roots of \(B\), \(C\) such that \(2a'\) is a
  root exactly when \(2a\) is. If \(P\) maps the depth-\(r\) filtration of
  \(a\) at \(x\) (`filtration`) into the depth-\(n\) filtration of \(a'\) at
  \(y\), and, when \(2a\) is a root, that of \(2a\) into that of \(2a'\),
  then \(P\) maps the root block \(U_{a,x,r}\) (`rootBlockSubgroup`) into
  \(U_{a',y,n}\).

*Pullback of indivisible roots.* Now let \(K_F\to K_L\) be any algebra
structure, \(B\) building data for \(H\) over \(K_F\) and
`R : IntegerValuationBuildingData.BaseChange (valuation L) B`.

- `baseChangeRoot`: the pullback \(a\mapsto a_{K_L}\) as a map from the
  indivisible roots of \(B\) to those of `R.buildingData`;
  `baseChangeRoot_val` records its value.
- `two_smul_baseChangeRoot_mem_iff`: \(2a_{K_L}\) is a root of
  `R.buildingData` if and only if \(2a\) is a root of \(B\).
- `baseChangeMap_mem_rootLieSpace`: \(X\mapsto X_{K_L}\) (from
  \(\operatorname{Lie}(H)\) over \(O_F\) to \(\operatorname{Lie}(H_{K_L})\)
  over \(O_L\)) carries the root space of \(a\) (`rootLieSpace`, the
  preimage of the span of the positive multiples of \(a\)) into the root
  space of \(a_{K_L}\).

## Proofs

*Roots.* By the Library's `mem_roots_baseChange_iff` and `roots_baseChange`
(module `GroupScheme/Torus/RootSupportBaseChange`), for a split torus the
roots of \(i_K\) are exactly the pullbacks of the roots of \(i\). If
\(a_K = m c\) with \(c\) a root of \(i_K\) and \(m\ge 2\), write \(c=b_K\)
with \(b\) a root of \(i\); then \((m b)_K = a_K\), and pullback of
characters of a split torus is injective
(`characterLattice_baseChange_bijective`, module
`GroupScheme/Torus/SplitLatticeBaseChange`), so \(m b=a\), contradicting the
indivisibility of \(a\). The same equivalence gives
`two_smul_baseChangeRoot_mem_iff`, since \(2a_{K_L}=(2a)_{K_L}\).

*Weight spans.* Induction over the supremum defining the span: a vector of
\(\mathfrak g_{na}\) is carried into \(\mathfrak g_{n a_K}\)
(`weightSpace_baseChange_mem`, module `GroupScheme/Torus/WeightBaseChange`),
and scalar extension of tangent vectors is additive. For generic tangent
vectors, `GenericLie.baseChangeMap` is `Lie.kernelFieldExtension` read
through `GenericLie.equiv`. The root-space statement unfolds `rootLieSpace`
to this.

*Root blocks.* \(U_{a,x,r}\) is generated by products \(u v\) with \(u\) in
the filtration of \(a\) and \(v\) in the double filtration
(`doubleFiltration`), which is the filtration of \(2a\) when \(2a\) is a
root and trivial otherwise; the hypotheses place \(P u\) and \(P v\) in the
generating set of \(U_{a',y,n}\).

*Coordinates.* `rootVectorLie_eq` and `blockVectorLie_eq` apply the cited
field-extension theorems to the data of `R`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): the proof of
Theorem 13.5.1 (§13.5) assembles the product comparison of Moy–Prasad
quotients over the maximal unramified extension from the torus comparison
and the comparisons for indivisible root blocks, and then descends it along
the maximal unramified extension by Galois fixed points; Proposition 12.9.4
identifies concave filtration subgroups and their integral models with
fixed points under a tame Galois group. The lemmas here, which concern
literal scalar extension of building data, are not stated there. They are
derived from the Library's base-change results for roots, weight spaces and
root coordinates cited above.
