# Transport to the fixed connected representation

`Langlands.Endoscopy.Real.ExtensionTransportStatement` states a comparison of two ways to present extensions. `ExtensionTransportStatement.of_indexTwo` proves a conditional application. The general statement is a derived implication of the scalar commutant principle for an irreducible unitary representation.

## The two presentations

Fix a group $G$ with a topology and an irreducible unitary Hilbert representation $\pi$ on $V$. Let $A$ be a group with a topology acting on $G$ by automorphisms $\varphi$. Give $G\rtimes A$ the product topology. Fix $q:C\to A$ and a complex character $\eta$ of its kernel. The labels $\rho$ range over `ComponentExtension q η`, the characters of $C$ extending $\eta$.

* In the first presentation choose for each $\rho$ a Hilbert representation $R_\rho$ of $G\rtimes A$. Assume each restriction to $G$ is continuously equivalent to $\pi$. The predicate `MatchesUpToEquivalence` requires, for every character $\chi$ of $A$, a bounded linear equivalence $e$ with

  $$R_{\rho\otimes\chi}(p)e=\chi(p_A)eR_\rho(p).$$

  Here $p_A$ is the projection of $p$ to $A$ and $\rho\otimes\chi=(\chi\circ q)\rho$. There is no coherence assumption on the equivalences.
* In the second presentation `linearAction` retains the operators of $\pi$ as linear endomorphisms of $V$. A `SemidirectExtension` acts on this very space with this precise restriction. `HasUniqueFixedMatching` asserts that there is exactly one family $M$ of these extensions satisfying **both** `IsEquivariantMatching` and the following compatibility. For every bounded $G$-intertwiner $j:V\to R_\rho.\mathrm{Space}$ and every $p\in G\rtimes A$,

  $$jM_\rho(p)=R_\rho(p)j.$$

The statement asserts that the first presentation implies the second. The reason to expect compatibility for all $j$ is that, relative to any chosen equivalence $e_\rho$ of restrictions, $e_\rho^{-1}j$ belongs to the scalar commutant of $\pi$. Conjugating the upstairs action by $e_\rho$ therefore gives operators independent of the chosen equivalence. In particular one may transport using $e e_\rho$ for the twisted label, which gives exact equivariance. The uniqueness condition concerns the supplied family $R$ and does not assert uniqueness of an extension of $\pi$.

## Index two and the real character relation

`of_indexTwo` assumes the transport statement and `Langlands.RealReductive.IndexTwoExtensionStatement`. Here $G$ is a topological group, $A$ is discrete of order two with specified nonidentity element $a$, $\varphi(a)$ is continuous, and $\pi$ is stable via a unitary intertwiner for this action. For each label, $R_\rho$ is irreducible unitary and its restriction contains $\pi$ via an isometric intertwining inclusion. Lean applies the surjectivity conclusion of the index-two statement to each inclusion. It turns that inclusion into a linear isometric equivalence and then a continuous linear equivalence to supply the restriction hypothesis of transport.

The application comes from Kaletha and Mezo, arXiv:2605.06922v1, §5.2, (5.2.5) and Lemma 5.2.5, pp. 33–36, source `kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`. Their fibres use containment on restriction. In the setting of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, (ECR) items (5)–(6), p. 196, one needs operators of extensions to compare choices. Source `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The exact matching can be used in `OuterCosetIndependenceStatement` under its additional component hypotheses. The identification of the labels, the normalization of the packet bijection including the sign correction, stability, equivariance up to equivalence and coverage of all extensions are separate issues.
