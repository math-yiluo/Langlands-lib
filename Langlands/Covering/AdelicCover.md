# The adelic cover: a restricted product of central extensions modulo a product relation

This module builds, from a family of central extensions and a family of
homomorphisms of their kernels to one commutative group, a central extension of
the restricted product of the bases. For a group extension mapping compatibly to
all the local extensions, it lifts the diagonal homomorphism of the quotient
group to the cover when a product formula holds; the lift is a section of the
pullback of the cover along that diagonal homomorphism. It is the
group-theoretic form of the adelic cover of Brylinski–Deligne, *Central
extensions of reductive groups by \(K_2\)*, Publ. Math. IHÉS 94 (2001), §10.4 and
§10.7 (printed pp. 70–72).

The construction is abstract. The index set, the local extensions, the
subgroups \(L_i\), the homomorphisms \(m_i\), \(\varphi_i\), \(h_i\) and the
product formula are data and hypotheses. The module contains no topology, no
local or global field and no Hilbert symbol; it does not construct the local
covers of Brylinski–Deligne and does not verify the hypotheses for them. The
index set is arbitrary: no finiteness is assumed. The declarations are in the
namespace `Langlands.Covering`.

## Data

* an index set \(I\) and central extensions
  \(1\to A_i\xrightarrow{\iota_i}E_i\xrightarrow{\pi_i}G_i\to 1\) (`S i`, with
  `hS i` saying that \(\iota_i(A_i)\) is central in \(E_i\));
* subgroups \(L_i\le E_i\) such that, for almost all \(i\), \(L_i\) meets
  \(\iota_i(A_i)\) trivially (`hL`: the preimage \(\iota_i^{-1}(L_i)\) is
  trivial);
* a commutative group \(C\) and homomorphisms \(m_i\colon A_i\to C\).

The module `Langlands.GroupTheory.ExtensionRestrictedProduct` provides the
central extension
\(1\to\prod'_i(A_i,\iota_i^{-1}(L_i))\to\prod'_i(E_i,L_i)\to\prod'_i(G_i,\pi_i(L_i))\to1\)
of restricted products for the cofinite filter (`restrictedProductExtension`,
`RestrictedKernel`, `RestrictedBase`) and the product map
\((a_i)\mapsto\prod_i m_i(a_i)\) on its kernel, a `finprod`
(`restrictedKernelProd`).

In Brylinski–Deligne §10.4 and §10.7, \(I\) is the set of places \(v\) of a
global field \(F\), \(E_v\) is the central extension (10.3.1) of \(G(F_v)\) by
\(A_v=\mu_v\), for almost all \(v\) the subgroup \(L_v\) is the lift of
\(G(\mathcal O_v)\) described just before (10.7.3), \(C=\mu\) is the group of
roots of unity of \(F\), and the \(m_v\) are the components of the map (10.4.1).
At a place \(v\) that is not complex, \(\mu_v\) is the group of roots of unity of
\(F_v\), which contains \(\mu\) with finite index \([\mu_v:\mu]\), and
\(m_v(\zeta)=\zeta^{[\mu_v:\mu]}\). At a complex place \(v\), Brylinski–Deligne
define \(\mu_v\) to be trivial, and \(m_v\) is the trivial homomorphism
\(\mu_v=1\to\mu\).

## The cover

* `adelicProduct S L m hL` is the product map, with values in the centre of
  \(C\), as the central pushout requires (`coe_adelicProduct`).
* `AdelicCover S L hS m hL` is the central pushout (`CentralPushout` of
  `Langlands.GroupTheory.ExtensionCentralPushout`) of the restricted product
  extension along the product map: the quotient of \(C\times\prod'_i(E_i,L_i)\)
  by the pairs \(\bigl((\prod_i m_i(a_i))^{-1},(\iota_i(a_i))_i\bigr)\).
* `adelicCoverExtension S L hS m hL` is the extension
  (`centralPushoutExtension`)
  \[
  1\to C\to\text{AdelicCover}\to\prod\nolimits'_i\bigl(G_i,\pi_i(L_i)\bigr)\to1,
  \]
  and `adelicCoverExtension_central` says that it is central. In the setting of
  Brylinski–Deligne it is, as an abstract group extension, the bottom row of
  (10.4.3), which they obtain as the inductive limit over larger and larger
  finite sets of places of the bottom rows of (10.7.4); the topology of
  (10.4.3) is not considered here.
* `adelicCoverOfRestricted S L hS m hL` is the homomorphism
  \(\prod'_i(E_i,L_i)\to\text{AdelicCover}\) (`centralPushoutFromOld`). It lies
  over the componentwise projection
  (`adelicCoverExtension_rightHom_ofRestricted`) and on the restricted kernel it
  is the product map followed by \(C\to\text{AdelicCover}\)
  (`adelicCoverOfRestricted_inl`).
* `ker_adelicCoverOfRestricted` (the product relation): the kernel of
  \(\prod'_i(E_i,L_i)\to\text{AdelicCover}\) is the group of the central
  families \((\iota_i(a_i))_i\), \((a_i)\) in the restricted kernel, with
  \(\prod_i m_i(a_i)=1\).
* `adelicCoverOfRestricted_surjective`: if some \(m_i\) is surjective, this map
  is surjective, so the cover is the quotient of the restricted product by the
  product relation.

## The local groups in the cover

Assume that \(I\) has decidable equality (needed for families supported at one
index).

* `adelicCoverOfLocal S L hS m hL i` is the homomorphism
  \(E_i\to\text{AdelicCover}\), the composite of the inclusion of the \(i\)-th
  factor (Mathlib's `RestrictedProduct.mulSingleMonoidHom`) and the map above.
* `adelicCoverOfLocal_inl`: on \(A_i\) it is \(m_i\) followed by
  \(C\to\text{AdelicCover}\).
* `adelicCoverExtension_rightHom_ofLocal`: the image of \(e\in E_i\) lies over
  the family supported at \(i\) with value \(\pi_i(e)\).
* `ker_adelicCoverOfLocal`: the kernel of \(E_i\to\text{AdelicCover}\) is
  \(\iota_i(\ker m_i)\); `adelicCoverOfLocal_injective`: it is injective when
  \(m_i\) is.
* `adelicCoverOfLocal_commute`: for \(i\ne j\) the images of \(e\in E_i\) and
  \(e'\in E_j\) commute.

## The rational lift

Let \(1\to K_0\to E_0\xrightarrow{p}G_0\to1\) be a group extension `S₀`, with
homomorphisms \(\varphi_i\colon E_0\to E_i\) and \(h_i\colon K_0\to A_i\) such
that \(\varphi_i\) restricts to \(h_i\) on \(K_0\), that is,
\(\varphi_i(x)=\iota_i(h_i(x))\) for \(x\in K_0\) (`hφh`), and, for every
\(e\in E_0\), \(\varphi_i(e)\in L_i\) for almost all \(i\) (`hφ`).

* `adelicCoverDiagonal S L hS m hL φ hφ` is the homomorphism
  \(E_0\to\text{AdelicCover}\), \(e\mapsto\) the class of \((\varphi_i(e))_i\)
  (the composite of `restrictedDiagonal` and `adelicCoverOfRestricted`).
* `adelicCoverDiagonal_inl`: it sends \(x\in K_0\) to the image of
  \(\prod_i m_i(h_i(x))\in C\).

Assume the product formula \(\prod_i m_i(h_i(x))=1\) for all \(x\in K_0\)
(`hprod`).

* `ker_rightHom_le_ker_adelicCoverDiagonal`: the diagonal homomorphism is
  trivial on \(K_0=\ker p\).
* `adelicCoverRationalLift S L hS m hL S₀ φ hφ h hφh hprod` is the induced
  homomorphism \(G_0\to\text{AdelicCover}\): its composite with \(p\) is the
  diagonal homomorphism (`adelicCoverRationalLift_rightHom`,
  `adelicCoverRationalLift_comp_rightHom`), and
  `adelicCoverRationalLift_unique` says that it is the only homomorphism
  \(\sigma\) with \(\sigma\circ p\) equal to the diagonal homomorphism.

Let moreover \(\psi_i\colon G_0\to G_i\) be homomorphisms covered by the
\(\varphi_i\), that is, \(\pi_i\circ\varphi_i=\psi_i\circ p\) (`hψ`).

* `adelicCoverExtension_rightHom_rationalLift`: the image of the lift of
  \(g\in G_0\) in the restricted base has \(i\)-th component \(\psi_i(g)\).
* `adelicCoverExtension_rightHom_comp_rationalLift`: the lift lies over the
  diagonal of \(G_0\): composed with the projection of the cover to the
  restricted base, it is the diagonal homomorphism
  \(\delta\colon g\mapsto(\psi_i(g))_i\) of `restrictedDiagonal`, whose
  existence is `eventually_mem_map_rightHom`. So the rational lift \(\sigma\)
  is a lift of \(\delta\) to the cover, equivalently a homomorphic section
  \(g\mapsto(\sigma(g),g)\) of the pullback of the cover along \(\delta\).
  Without further hypotheses it need not give a splitting over the image of
  \(\delta\). For example, take one index, the extension
  \(1\to C_2\to C_4\to C_2\to 1\), \(L=1\), \(m=\mathrm{id}\), \(K_0=1\),
  \(E_0=G_0=C_4\), \(p\) and \(\varphi\) the identity, and \(\psi\) the
  quotient map \(C_4\to C_2\). Then the cover is isomorphic to \(C_4\), with
  the lift corresponding to the identity of \(C_4\). The image of \(\delta\) is
  all of \(C_2\), and the cover \(C_4\to C_2\) does not split over it.
* `adelicCoverRationalLift_injective`: the lift is injective when the
  \(\psi_i\) are jointly injective, that is, when \(1\) is the only
  \(g\in G_0\) with \(\psi_i(g)=1\) for all \(i\) (`hinj`). Under this
  hypothesis \(\delta\) is injective and identifies \(G_0\) with its image, so,
  by the previous item, \(\sigma\circ\delta^{-1}\) is a splitting of the cover
  over the diagonal image of \(G_0\). The module does not state this splitting
  as a separate declaration.

In Brylinski–Deligne (10.7.1)–(10.7.4), \(E_0\) is the extension \(E_1\) of
\(G(X-S_1)\) by \(K_0=H^0(X-S_1,K_2)\) of (10.7.1), mapping to the local
extensions (10.7.2) and to the lifts of \(G(\mathcal O_v)\) for
\(v\in X-S_1\) as in (10.7.3), and the product formula is their statement that
the first vertical map of (10.7.3) composed with the map (10.4.1) vanishes,
which comes from the reciprocity law for the Hilbert symbols stated with
(10.4.1); the exact sequence (10.4.2), which they take from C. C. Moore,
*Group extensions of \(p\)-adic and adelic linear groups*, Publ. Math. IHÉS 35
(1968), Theorem 7.4, refines that law. The lift
is the vertical arrow from \(G(X-S_1)\) in (10.7.4). The splitting over
\(G(F)\) in (10.4.3) is the inductive limit over \(S_1\), which this module
does not form.

## Proofs

Centrality of the cover and the description of the kernel and of the image of
`adelicCoverOfRestricted` are the three facts on central pushouts of
`Langlands.GroupTheory.ExtensionCentralPushoutKernel`
(`centralPushoutExtension_central`, `ker_centralPushoutFromOld`,
`centralPushoutFromOld_surjective`) applied to the product map; for the kernel,
the kernel of `adelicProduct` is that of `restrictedKernelProd`, since the two
differ by the inclusion of the centre of \(C\). Surjectivity uses that the
product map is onto \(C\) as soon as one \(m_i\) is: the family supported at
\(i\) with value \(a\) has product \(m_i(a)\) (`restrictedKernelProd_mulSingle`).
That the map is \(m_i\) on \(A_i\) is the same computation, after identifying
the family supported at \(i\) with value \(\iota_i(a)\) with the image of the
kernel family supported at \(i\) with value \(a\).

For `ker_adelicCoverOfLocal`: if the family supported at \(i\) with value
\(e\) is in the kernel, it is a central family \((\iota_k(a_k))_k\) with
\(\prod_k m_k(a_k)=1\); since the maps \(\iota_k\) are injective, \(a_k=1\) for
\(k\ne i\), so the product is \(m_i(a_i)=1\) and \(e=\iota_i(a_i)\). The
converse is `adelicCoverOfLocal_inl`. Families supported at distinct indices
commute in the restricted product, which gives `adelicCoverOfLocal_commute`.

For `adelicCoverDiagonal_inl`: the diagonal image of \(x\in K_0\) is the image
of the central family \((\iota_i(h_i(x)))_i\), whose kernel family
\((h_i(x))_i\) lies in the restricted kernel because \(\varphi_i(x)\in L_i\)
for almost all \(i\); the map to the cover is the product map on such families.
Under the product formula the diagonal homomorphism therefore kills
\(K_0=\ker p\) and descends to \(G_0\) (`MonoidHom.liftOfSurjective`).
Uniqueness and the statements on the projection of the lift are checked on a
preimage in \(E_0\) of each element of \(G_0\); injectivity follows because an
element in the kernel of the lift has \(\psi_i(g)=1\) for every \(i\).
