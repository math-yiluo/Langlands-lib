# Kernel, image and centrality of a central pushout

Let \(1\to A\xrightarrow{\iota}E\to B\to 1\) be a central extension `S`, with
\(\iota\) = `S.inl` and `hS` saying that the image of \(\iota\) is central in
\(E\), and let \(j\colon A\to Z(D)\) be a homomorphism to the centre of a group
\(D\). The module `Langlands.GroupTheory.ExtensionCentralPushout` defines the
central pushout \(D\times^{A}E\) (`CentralPushout S hS j`), the quotient of
\(D\times E\) by the pairs \((j(a)^{-1},\iota(a))\), with the maps \(D\to D\times^{A}E\)
(`centralPushoutInl`) and \(E\to D\times^{A}E\) (`centralPushoutFromOld`) and the
extension \(1\to D\to D\times^{A}E\to B\to 1\) (`centralPushoutExtension`). This
module adds three facts about them. The declarations are in the namespace
`Langlands.GroupTheory`.

* `ker_centralPushoutFromOld`: the kernel of \(E\to D\times^{A}E\) is
  \(\iota(\ker j)\).
* `centralPushoutFromOld_surjective`: if \(j\) is onto \(D\) (every
  \(d\in D\) is \(j(a)\) for some \(a\in A\), hypothesis `hj`), the map
  \(E\to D\times^{A}E\) is surjective.
* `centralPushoutExtension_central`: if \(D\) is commutative (hypothesis `hD`),
  the pushout extension \(1\to D\to D\times^{A}E\to B\to 1\) is central.

These are standard properties of the pushout of a central extension along a map
of kernels; in Brylinski–Deligne, *Central extensions of reductive groups by
\(K_2\)*, Publ. Math. IHÉS 94 (2001), §10.4 and §10.7, they are used for the
pushout of a product of local central extensions along the product map of
their kernels, which the module `Langlands.Covering.AdelicCover` formalizes.

## Proofs

The membership criterion `mem_centralPushoutRelation` says that a pair lies in
the relation exactly when it is \((j(a)^{-1},\iota(a))\) for some \(a\in A\).

* Kernel. If \(e\) maps to the identity, the pair \((1,e)\) lies in the
  relation, so \((1,e)=(j(a)^{-1},\iota(a))\) for some \(a\); then
  \(j(a)=1\) and \(e=\iota(a)\). Conversely the image of \(\iota(a)\) equals the
  image of \(j(a)\in D\) (`centralPushout_agree`), which is trivial when
  \(a\in\ker j\).
* Surjectivity. Every element is the class of a pair \((d,e)\), which is the
  product of the images of \(d\) and \(e\) (`centralPushoutQuotient_pair`).
  Writing \(d=j(a)\), the image of \(j(a)\) is the image of \(\iota(a)\), so the
  class is the image of \(\iota(a)e\in E\).
* Centrality. Write an element as the product of the images of \(d'\in D\) and
  \(e\in E\). The image of \(d\in D\) commutes with the image of \(e\)
  (`centralPushout_commute`) and, \(D\) being commutative, with the image of
  \(d'\).
