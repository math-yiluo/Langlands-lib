# Stable unitary representations in an index-two extension

`Langlands.RealReductive.IndexTwoExtensionStatement` isolates the passage from containment to extension in the real disconnected character formula. This is a derived statement in Hilbert spaces. The module states it without a proof.

## Statement

Let $G$ be a topological group and let $A=\{1,a\}$ be discrete of order two, acting on $G$ by automorphisms with $\varphi(a)$ continuous. Equip $G\rtimes_\varphi A$ with the topology of the two coordinates. Let $\pi$ be a jointly continuous, topologically irreducible unitary representation of $G$ on a complex Hilbert space. Assume a surjective complex-linear isometry $U$ intertwines $\pi$ with $\pi\circ\varphi(a)$. There is no order condition on $U$.

* There exists a jointly continuous irreducible unitary representation of the semidirect product whose restriction is isometrically equivalent to $\pi$. Its space can be taken in the same universe as the space of $\pi$.
* For **any** jointly continuous irreducible unitary representation $\rho$ of the semidirect product, every complex-linear isometric embedding of $\pi$ intertwining the restriction of $\rho$ along `SemidirectProduct.inl` is surjective. The space of $\rho$ may lie in a different universe.

The second assertion is stronger than existence of some extension. It turns a specified copy of $\pi$ in a representation over it into an identification of the whole restriction. The irreducibility hypotheses use closed invariant subspaces. No finite dimension or admissibility condition is imposed.

## Origin and application

* Kaletha and Mezo, arXiv:2605.06922v1, §5.2, pp. 32–33, especially the definition before (5.2.4) and (5.2.5), `kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, pp. 196–197, items (5)–(6) after (ECR) and the extension argument, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

In the first source the real representation fibre is defined using containment of a constituent on restriction. The second uses extensions of a representation of even special orthogonal real points. For the pinned outer involution, the present statement connects these formulations once the packet supplies stability, the Hilbert realizations and the isometric inclusion. Those inputs, the identification of dual labels, and equivariance under the component sign are separate from this assertion. Without stability, an irreducible representation upstairs can restrict to two inequivalent conjugate constituents.

One route uses the scalar commutant on the irreducible unitary space to normalize $U$ to an involution $T$ by a scalar of modulus one. This gives the extension with component operator $T$. For the second assertion, let $R=\rho(1,a)$ and let $j$ be the given embedding. At least one of $j+RjT$ and $j-RjT$ is nonzero. Such a map $B$ intertwines the full action with the extension using $T$ or $-T$. The operator $B^*B$ commutes with $\pi$, so is a positive scalar times the identity. Thus $B$ has closed range and is onto by irreducibility upstairs. Then $B^{-1}j$ is a nonzero scalar by the same commutant argument. This explains why the conclusion concerns the original $j$.
